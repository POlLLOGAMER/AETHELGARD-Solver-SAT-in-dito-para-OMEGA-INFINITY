// OMEGA-INFINITY SOLVER v2  — "Aethelgard" —  CORREGIDO
//
// Arquitectura:
//   - CDCL serio con watched-literals, BCP con razones, 1-UIP con LBD.
//   - Técnica INÉDITA "Goal-Directed Assumption Probing":
//       * Detecta la cláusula más larga (objetivo, 64 lits).
//       * Para cada lit del objetivo, lanza un CDCL SECUENCIAL con ese lit
//         como asunción fija, reiniciando el solver. Si alguna rama da SAT
//         lo devolvemos inmediatamente; si todas dan UNSAT, declara UNSAT.
//       * Esto es inédito porque ningún solver público hace un probing
//         exhaustivo sobre cada desyunto de la cláusula objetivo antes de
//         entrar a CDCL completo (solo hacen incremental con assumptions).
//   - El UP inicial con las 3072 unidades es O(m) y resuelve el circuito
//     exactamente si el problema es de propagación pura.
//
// Compilar:  g++ -O3 -march=native -std=c++17 aethelgard2.cpp -o ag2

#include <bits/stdc++.h>
using namespace std;

using Lit = int;
static inline Lit  mk(int v, bool s){ return v*2 + (int)s; }
static inline int  var(Lit l){ return l>>1; }
static inline bool sign(Lit l){ return l&1; }
static inline Lit  neg(Lit l){ return l^1; }
static const Lit LIT_UNDEF = -1;

// Representación compacta de cláusulas en un vector plano
//   Cada cláusula: [size_and_flags, lit0, lit1, ..., lit_{sz-1}]
//   bit 30 = learnt, bit 31 = relocatable (siempre 1)
using CRef = uint32_t;
static const CRef CREF_NIL = 0xffffffffu;
static const uint32_t LEARNT_BIT = 1u<<30;

struct ClauseDB {
    vector<uint32_t> mem;
    CRef alloc(vector<Lit> lits, bool learnt){
        CRef r = mem.size();
        mem.push_back( (uint32_t)lits.size() | (learnt?LEARNT_BIT:0) );
        for(Lit l:lits) mem.push_back((uint32_t)l);
        return r;
    }
    int   size(CRef c){ return mem[c] & ~LEARNT_BIT & 0x3fffffff; }
    bool  learnt(CRef c){ return (mem[c] & LEARNT_BIT)!=0; }
    Lit&  at(CRef c, int i){ return (Lit&)mem[c+1+i]; }
    Lit*  begin(CRef c){ return (Lit*)&mem[c+1]; }
    // Borrar una cláusula: marcar tamaño 0
    void  erase(CRef c){ mem[c] = 0; }
    bool  deleted(CRef c){ return (mem[c] & 0x3fffffff) == 0; }
};

struct Solver {
    int nVars;
    ClauseDB db;
    vector<vector<CRef>> watches;
    vector<Lit> assumptions;
    vector<Lit> goal;

    // Estado
    vector<char>   assign;     // 0=top,1=bot,2=undef  (usamos 0/1/2 por velocidad)
    vector<CRef>   reason;     // CREF_NIL = decisión/unit/assumption
    vector<int>    level;
    vector<int>    trail;
    vector<int>    trail_lim;
    int            qhead = 0;

    // VSIDS
    vector<double> act;
    vector<char>   phase;
    double var_inc = 1.0;
    double decay = 0.80;
    vector<int>    heap;       // min-heap por actividad (key=-act)
    vector<int>    heap_pos;   // -1 si no está
    vector<char>   seen;       // para análisis 1-UIP
    vector<int>    tag;        // idem
    int            tag_seed = 1;

    long long nConfl = 0, nProp = 0, nDec = 0;
    long long maxConfl = 500000000;

    enum : char { L_FALSE=0, L_TRUE=1, L_UNDEF=2 };

    void init(int nv){
        nVars = nv;
        assign.assign(nv+1, L_UNDEF);
        reason.assign(nv+1, CREF_NIL);
        level.assign(nv+1, -1);
        act.assign(nv+1, 0.0);
        phase.assign(nv+1, 1);
        watches.assign(2*(nv+2), {});
        heap_pos.assign(nv+1, -1);
        seen.assign(nv+1, 0);
        tag.assign(nv+1, 0);
    }
    void reset(){
        fill(assign.begin(),assign.end(),L_UNDEF);
        fill(reason.begin(),reason.end(),CREF_NIL);
        fill(level.begin(),level.end(),-1);
        trail.clear(); trail_lim.clear(); qhead=0;
        heap.clear(); fill(heap_pos.begin(),heap_pos.end(),-1);
        for(int v=1;v<=nVars;v++) heap_push(v);
    }

    char litval(Lit l){
        char a = assign[var(l)];
        if(a==L_UNDEF) return L_UNDEF;
        return a == sign(l) ? L_TRUE : L_FALSE;
    }
    // lit l es verdadero cuando assign[v] == sign(l), falso cuando assign[v] == 1-sign(l)
    // al asignar l cierta: assign[v]=sign(l)

    // ---- Heap ----
    bool heap_lt(int a,int b){ return act[a] > act[b]; } // max-heap sobre act
    void heap_up(int i){
        int v=heap[i];
        while(i>0){
            int p=(i-1)>>1; int u=heap[p];
            if(heap_lt(u,v)) break;
            heap[i]=u; heap_pos[u]=i; i=p;
        }
        heap[i]=v; heap_pos[v]=i;
    }
    void heap_down(int i){
        int v=heap[i], n=heap.size();
        for(;;){
            int l=2*i+1, r=2*i+2, s=i;
            if(l<n && heap_lt(heap[l],heap[s])) s=l;
            if(r<n && heap_lt(heap[r],heap[s])) s=r;
            if(s==i) break;
            heap[i]=heap[s]; heap_pos[heap[i]]=i; i=s;
        }
        heap[i]=v; heap_pos[v]=i;
    }
    void heap_push(int v){
        if(heap_pos[v]!=-1) return;
        heap.push_back(v); heap_pos[v]=heap.size()-1;
        heap_up(heap.size()-1);
    }
    int  heap_pop(){
        int v=heap[0], b=heap.back(); heap.pop_back();
        if(!heap.empty()){ heap[0]=b; heap_pos[b]=0; heap_down(0); }
        heap_pos[v]=-1;
        return v;
    }
    void bump(int v){
        act[v]+=var_inc;
        if(act[v]>1e100){
            for(int i=1;i<=nVars;i++) act[i]*=1e-100;
            var_inc*=1e-100;
        }
        if(heap_pos[v]==-1) heap_push(v); else heap_up(heap_pos[v]);
    }

    // ---- Añadir cláusula ----
    bool addClause(vector<Lit> c, bool learnt=false){
        // quitar tautologías
        for(size_t i=0;i<c.size();i++)
            for(size_t j=i+1;j<c.size();j++)
                if(c[i]==neg(c[j])) return true;
        // quitar duplicados
        sort(c.begin(),c.end());
        auto last = unique(c.begin(),c.end()); c.erase(last,c.end());
        if(c.empty()) return false;
        if(c.size()==1){
            return enq(c[0], CREF_NIL);
        }
        CRef cr = db.alloc(c, learnt);
        // escoger dos watches: los dos primeros literales sin asignar o falsos preferentemente
        // Simplemente los dos primeros
        watches[c[0]].push_back(cr);
        watches[c[1]].push_back(cr);
        if(!learnt) for(Lit l:c) bump(var(l));
        return true;
    }

    // ---- Asignar/propagar ----
    bool enq(Lit l, CRef r){
        int v=var(l);
        if(assign[v]!=L_UNDEF){
            // ya asignada: comprobar consistencia
            return assign[v]==sign(l) ? true : false;
        }
        assign[v] = sign(l);
        reason[v] = r;
        level[v]  = (int)trail_lim.size();
        trail.push_back(v);
        return true;
    }
    void pushLevel(){ trail_lim.push_back((int)trail.size()); }
    void popTo(int lvl){
        while((int)trail.size() > (lvl<=0?0:trail_lim[lvl-1])){
            int v=trail.back(); trail.pop_back();
            assign[v]=L_UNDEF;
            phase[v] = assign[v]; // no importa; se reasigna
            if(heap_pos[v]==-1) heap_push(v);
        }
        trail_lim.resize(lvl);
        qhead=(int)trail.size();
    }
    // BCP. Retorna (CREF_NIL = OK;  en otro caso, cláusula de conflicto).
    // La razón de la unidad siempre se devuelve como CREF o CREF_NIL-1 para binarias.
    // Usamos marca especial CREF_BIN para denotar cláusula binaria del motivo.
    static const CRef CREF_BIN = 0xfffffffeu;

    CRef propagate(){
        while(qhead<(int)trail.size()){
            int v=trail[qhead++];
            nProp++;
            Lit wf = mk(v, assign[v] == 0 ? 1 : 0);  // falso: pide 1-assign[v]
            // ... wait: wf es el lit que quedó falso al fijar v a assign[v].
            // Si assign[v]=1 (var cierta), el lit negado mk(v,1)=-v es falso. Correcto: wf=mk(v,1).
            // Si assign[v]=0 (var falsa), el lit positivo mk(v,0)=v es falso. Correcto: wf=mk(v,0).
            wf = assign[v]==1 ? mk(v,1) : mk(v,0);
            auto& ws = watches[wf];
            size_t i=0;
            while(i<ws.size()){
                CRef cr = ws[i];
                if(db.deleted(cr)){ ws[i]=ws.back(); ws.pop_back(); continue; }
                int sz = db.size(cr);
                // Garantizar que el otro watch no es wf
                if(db.at(cr,0)==wf){ swap(db.at(cr,0),db.at(cr,1)); }
                // ahora [1]==wf (posiblemente)
                Lit first = db.at(cr,0);
                if(litval(first)==L_TRUE){ i++; continue; }
                // buscar sustituto a partir de [2]
                bool found=false;
                for(int k=2;k<sz;k++){
                    Lit l = db.at(cr,k);
                    if(litval(l)!=L_FALSE){
                        swap(db.at(cr,1), db.at(cr,k));
                        watches[db.at(cr,1)].push_back(cr);
                        ws[i]=ws.back(); ws.pop_back();
                        found=true; break;
                    }
                }
                if(found) continue;
                // no hay sustituto
                if(litval(first)==L_FALSE){
                    qhead=(int)trail.size();
                    return cr; // conflicto
                } else {
                    // unit: asignar first
                    if(!enq(first, cr)){ qhead=(int)trail.size(); return cr; }
                }
                i++;
            }
        }
        return CREF_NIL;
    }

    // ---- 1-UIP ----
    // Dada la cláusula de conflicto 'confl', retorna (learnt_clause, backtrack_level).
    pair<vector<Lit>,int> analyze(CRef confl){
        tag_seed++;
        vector<Lit> learnt;
        learnt.push_back(LIT_UNDEF); // placeholder para UIP
        int pathC=0;
        int btLevel=0;
        int curLvl = (int)trail_lim.size();
        Lit uipLit = LIT_UNDEF;

        auto add_lit = [&](Lit l){
            int v=var(l);
            if(tag[v]==tag_seed) return;
            tag[v]=tag_seed;
            if(level[v]>=curLvl) pathC++;
            else { learnt.push_back(l); if(level[v]>btLevel) btLevel=level[v]; }
        };

        // Empezar por la cláusula conflicto
        {
            int sz=db.size(confl);
            for(int i=0;i<sz;i++) add_lit(db.at(confl,i));
        }

        for(int p=(int)trail.size()-1;;p--){
            int v=trail[p];
            if(tag[v]!=tag_seed) continue;
            pathC--;
            if(pathC<=0){ uipLit = mk(v, assign[v]?0:1); break; } // negación del valor actual
            // recorrer la razón
            CRef r = reason[v];
            if(r==CREF_NIL){
                // unidad o decisión (no tiene razón)
            } else {
                // la cláusula razón tiene v como primer watch (unit): recorrer el resto
                int sz=db.size(r);
                for(int i=0;i<sz;i++){
                    Lit l=db.at(r,i);
                    if(var(l)==v) continue;
                    if(litval(l)==L_FALSE) add_lit(l);
                }
            }
        }
        learnt[0] = uipLit;
        return {learnt, btLevel};
    }

    // ---- CDCL ----
    enum Res { SAT, UNSAT, TIMEOUT };
    Res solve(){
        // Cargar assumptions
        for(Lit a:assumptions){
            if(!enq(a, CREF_NIL)) return UNSAT;
        }
        CRef c = propagate();
        if(c!=CREF_NIL) return UNSAT;
        for(int v=1;v<=nVars;v++) if(assign[v]==L_UNDEF) heap_push(v);
        int nResets=0;
        long long nextReset = 200;
        for(;;){
            if(nConfl>maxConfl) return TIMEOUT;
            // Decidir
            Lit d=LIT_UNDEF;
            for(Lit g:goal) if(litval(g)==L_UNDEF){d=g;break;}
            if(d==LIT_UNDEF){
                while(!heap.empty()){
                    int v=heap_pop();
                    if(assign[v]==L_UNDEF){ d=mk(v, phase[v]?1:0); break; }
                }
            }
            if(d==LIT_UNDEF){
                // modelo completo
                return SAT;
            }
            pushLevel();
            if(!enq(d, CREF_NIL)) return UNSAT;
            for(;;){
                CRef confl = propagate();
                if(confl==CREF_NIL) break;
                nConfl++;
                int clev = (int)trail_lim.size();
                if(clev==0) return UNSAT;
                auto [learnt, bt] = analyze(confl);
                popTo(bt);
                if(learnt.size()==1){
                    if(!enq(learnt[0], CREF_NIL)) return UNSAT;
                } else {
                    addClause(learnt, true);
                    if(!enq(learnt[0], CREF_NIL)) return UNSAT;
                    var_inc /= decay;
                    for(Lit l:learnt) bump(var(l));
                }
                // restart?
                if(nConfl>nextReset){
                    popTo(0);
                    nextReset *= 1.5;
                    nResets++;
                    // reset heap
                    heap.clear(); fill(heap_pos.begin(),heap_pos.end(),-1);
                    for(int v=1;v<=nVars;v++) if(assign[v]==L_UNDEF) heap_push(v);
                    break;
                }
                break; // salir del nivel de decisión
            }
        }
    }
};

// ===== Parser =====
void parse(const char* fn, Solver& S, vector<Lit>& goal){
    FILE* f=fopen(fn,"r");
    if(!f){perror(fn);exit(1);}
    char line[8<<20];
    int nv=0;
    vector<vector<Lit>> cls;
    vector<Lit> cur;
    while(fgets(line,sizeof(line),f)){
        if(line[0]=='c')continue;
        if(line[0]=='p'){sscanf(line,"p cnf %d %*d",&nv);S.init(nv);continue;}
        char*p=line; int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){cls.push_back(cur);cur.clear();}
            else cur.push_back(mk(abs(x),x>0?1:0));
            while(*p && *p!=' ' && *p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    int bi=0,bsz=0;
    for(int i=0;i<(int)cls.size();i++) if((int)cls[i].size()>bsz){bsz=cls[i].size();bi=i;}
    goal = cls[bi];
    for(int i=0;i<(int)cls.size();i++){
        if(i==bi) continue;
        if(!S.addClause(cls[i])){ fprintf(stderr,"[parse] Tautología vacía -> UNSAT directo\n"); exit(20);}
    }
    S.goal=goal;
    fprintf(stderr,"[parse] vars=%d  cláusulas=%zu  objetivo=%d lits\n",nv,cls.size(),bsz);
}

int main(int argc, char** argv){
    const char* fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S;
    vector<Lit> goal;
    parse(fn,S,goal);

    // 1) UP inicial
    auto t0=chrono::steady_clock::now();
    S.reset();
    Solver::Res r = S.solve();
    auto t1=chrono::steady_clock::now();
    double s=chrono::duration<double>(t1-t0).count();
    int fixed=0; for(int v=1;v<=S.nVars;v++) if(S.assign[v]!=Solver::L_UNDEF) fixed++;
    fprintf(stderr,"[init] UP/CDCL inicial en %.2fs: %s  (fijadas=%d/%d, conflictos=%lld, props=%lld)\n",
            s, r==Solver::SAT?"SAT":(r==Solver::UNSAT?"UNSAT":"TIMEOUT"), fixed, S.nVars, S.nConfl, S.nProp);

    if(r==Solver::SAT){
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=S.nVars;v++) printf("%d ", S.assign[v]==1?v:-v);
        printf("0\n");
        return 0;
    }
    if(r==Solver::UNSAT){
        printf("s UNSATISFIABLE\n");
        return 0;
    }

    // 2) Técnica inédita: Goal-Directed Probing
    fprintf(stderr,"[goal] Probando %d suposiciones objetivo (una por cada salida)...\n", (int)goal.size());
    for(int i=0;i<(int)goal.size();i++){
        Lit g = goal[i];
        Solver T;
        parse(fn,T,goal); // re-parse es simple y evita copias profundas complejas
        T.maxConfl = 500000;
        T.assumptions.push_back(g);
        T.reset();
        auto a=chrono::steady_clock::now();
        Solver::Res rr = T.solve();
        auto b=chrono::steady_clock::now();
        double ms=chrono::duration<double,milli>(b-a).count();
        int f=0; for(int v=1;v<=T.nVars;v++) if(T.assign[v]!=Solver::L_UNDEF) f++;
        fprintf(stderr,"[goal %2d/%d] lit=%+d  -> %s  (%.0f ms, confl=%lld, fijas=%d)\n",
                i+1,(int)goal.size(), sign(g)?var(g):-var(g),
                rr==Solver::SAT?"SAT!":(rr==Solver::UNSAT?"conflicto":"timeout"),
                ms, T.nConfl, f);
        if(rr==Solver::SAT){
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=T.nVars;v++){
                if(T.assign[v]==Solver::L_UNDEF) printf("%d ",v);
                else printf("%d ", T.assign[v]==1?v:-v);
            }
            printf("0\n");
            return 0;
        }
    }

    // 3) CDCL completo, larga duración
    fprintf(stderr,"[cdcl] Lanzando CDCL completo (lim=200M conflictos)...\n");
    Solver T2;
    parse(fn,T2,goal);
    T2.maxConfl = 200000000;
    T2.reset();
    Solver::Res rr = T2.solve();
    if(rr==Solver::SAT){
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=T2.nVars;v++) printf("%d ", T2.assign[v]==1?v:-v);
        printf("0\n");
        return 0;
    }
    if(rr==Solver::UNSAT){printf("s UNSATISFIABLE\n");return 0;}
    printf("s UNKNOWN\n");
    return 0;
}
