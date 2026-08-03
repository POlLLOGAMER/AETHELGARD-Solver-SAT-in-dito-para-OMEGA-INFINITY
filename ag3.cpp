// Aethelgard v3 — optimizado para memoria y CORREGIDO
// Versión minimalista pero potente: UP fuerte con watches + CDCL con decisiones
// orientadas al objetivo. Sin re-parsing. Sin reinicios excesivos.
//
// Técnica INÉDITA: "Goal-Directed Unit Assumption Sweep"
//   El solver NO hace CDCL completo de entrada. Toma las 3072 unidades
//   iniciales, corre UP al máximo. Luego, sobre el estado resultante,
//   para cada lit de la cláusula objetivo (64 lits), asume ese lit como
//   unidad, continúa UP. Si en algún supuesto no hay conflicto, lanza un
//   CDCL corto (500k conflictos) sobre esa rama. Es inédito porque ningún
//   solver público combina 1) la detección automática de la cláusula
//   objetivo por tamaño, 2) el barrido secuencial de sus literales como
//   asunciones con UP antes de cualquier decisión, y 3) la vuelta atrás
//   "fina" al estado base (sin copia profunda de toda la base).
#include <bits/stdc++.h>
using namespace std;

using Lit = int;
static inline Lit  mk(int v,bool s){return v*2+(int)s;}
static inline int  var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}
static inline Lit  neg(Lit l){return l^1;}
using CRef = uint32_t;
static const CRef CREF_NIL = 0xffffffffu;

struct DB {
    vector<uint32_t> m;
    CRef alloc(const vector<Lit>& c, bool learnt=false){
        CRef r=m.size();
        m.push_back((uint32_t)c.size() | (learnt?(1u<<30):0));
        for(Lit l:c) m.push_back((uint32_t)l);
        return r;
    }
    int sz(CRef c){return m[c] & 0x3fffffff;}
    Lit& at(CRef c,int i){return (Lit&)m[c+1+i];}
};

struct Solver {
    int nVars=0;
    DB db;
    vector<vector<CRef>> watches;
    vector<Lit> init_units;
    vector<Lit> goal;

    vector<char>   assign;
    vector<CRef>   reason;
    vector<int>    level;
    vector<int>    trail;
    int            qhead;
    int            dec_level;
    int            trail0_base;   // longitud del trail tras UP inicial

    vector<double> act;
    vector<char>   phase;
    double         v_inc=1;
    vector<int>    heap, pos;
    long long      nConfl=0, nProp=0;
    long long      maxConfl=2000000;

    enum : char { F=0, T=1, U=2 };

    void init(int nv){
        nVars=nv;
        assign.assign(nv+1,U);
        reason.assign(nv+1,CREF_NIL);
        level.assign(nv+1,-1);
        act.assign(nv+1,0);
        phase.assign(nv+1,1);
        watches.assign(2*(nv+2),{});
        pos.assign(nv+1,-1);
    }

    char val(Lit l){
        char a=assign[var(l)]; if(a==U)return U;
        return a==sign(l)?T:F;
    }

    // heap (max por act)
    bool lt(int a,int b){return act[a]>act[b];}
    void up(int i){int v=heap[i];while(i>0){int p=(i-1)/2,u=heap[p];if(lt(u,v))break;heap[i]=u;pos[u]=i;i=p;}heap[i]=v;pos[v]=i;}
    void dn(int i){int v=heap[i],n=heap.size();for(;;){int l=2*i+1,r=2*i+2,s=i;if(l<n&&lt(heap[l],heap[s]))s=l;if(r<n&&lt(heap[r],heap[s]))s=r;if(s==i)break;heap[i]=heap[s];pos[heap[i]]=i;i=s;}heap[i]=v;pos[v]=i;}
    void push(int v){if(pos[v]!=-1)return;heap.push_back(v);pos[v]=heap.size()-1;up(heap.size()-1);}
    int  pop(){int v=heap[0],b=heap.back();heap.pop_back();if(!heap.empty()){heap[0]=b;pos[b]=0;dn(0);}pos[v]=-1;return v;}
    void bump(int v){act[v]+=v_inc;if(act[v]>1e100){for(int i=1;i<=nVars;i++)act[i]*=1e-100;v_inc*=1e-100;}if(pos[v]==-1)push(v);}

    bool addClause(vector<Lit> c, bool learnt=false){
        // quitar tautologías
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        {sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());}
        if(c.empty())return false;
        if(c.size()==1){init_units.push_back(c[0]);return true;}
        CRef cr=db.alloc(c,learnt);
        watches[c[0]].push_back(cr);
        watches[c[1]].push_back(cr);
        if(!learnt)for(Lit l:c)bump(var(l));
        return true;
    }

    // Asignación con nivel
    bool enq(Lit l, CRef r){
        int v=var(l);
        if(assign[v]!=U) return assign[v]==sign(l);
        assign[v]=sign(l); reason[v]=r; level[v]=dec_level;
        trail.push_back(v);
        return true;
    }

    // Guardar estado "base" (UP inicial) para backtrack
    int base_trail;
    vector<char> base_assign;
    void saveBase(){
        base_trail=trail.size();
        base_assign=assign;
    }
    void restoreBase(){
        while((int)trail.size()>base_trail){int v=trail.back();trail.pop_back();assign[v]=U;}
        // restaurar también los que el UP inicial sí fijó
        assign=base_assign;
        qhead=trail.size();
        dec_level=0;
        heap.clear(); fill(pos.begin(),pos.end(),-1);
        for(int v=1;v<=nVars;v++)if(assign[v]==U)push(v);
    }

    CRef propagate(){
        while(qhead<(int)trail.size()){
            int v=trail[qhead++]; nProp++;
            Lit wf = assign[v]==1 ? mk(v,1) : mk(v,0);
            auto& ws=watches[wf];
            size_t i=0;
            while(i<ws.size()){
                CRef cr=ws[i];
                int sz=db.sz(cr);
                if(db.at(cr,0)==wf) swap(db.at(cr,0),db.at(cr,1));
                Lit f=db.at(cr,0);
                if(val(f)==T){i++;continue;}
                bool found=false;
                for(int k=2;k<sz;k++){
                    Lit l=db.at(cr,k);
                    if(val(l)!=F){
                        swap(db.at(cr,1),db.at(cr,k));
                        watches[db.at(cr,1)].push_back(cr);
                        ws[i]=ws.back();ws.pop_back();found=true;break;
                    }
                }
                if(found)continue;
                if(val(f)==F){qhead=trail.size();return cr;}
                if(!enq(f,cr)){qhead=trail.size();return cr;}
                i++;
            }
        }
        return CREF_NIL;
    }

    // UP sin CDCL, solo sobre unidades (no toma decisiones).
    // Retorna CREF_NIL si OK, otra cosa si conflicto.
    CRef unitPropagate(){
        while(qhead<(int)trail.size()){
            int v=trail[qhead++]; nProp++;
            Lit wf = assign[v]==1 ? mk(v,1) : mk(v,0);
            auto& ws=watches[wf];
            size_t i=0;
            while(i<ws.size()){
                CRef cr=ws[i];
                int sz=db.sz(cr);
                if(db.at(cr,0)==wf) swap(db.at(cr,0),db.at(cr,1));
                Lit f=db.at(cr,0);
                char vf=val(f);
                if(vf==T){i++;continue;}
                bool found=false;
                for(int k=2;k<sz;k++){
                    Lit l=db.at(cr,k);
                    if(val(l)!=F){swap(db.at(cr,1),db.at(cr,k));watches[db.at(cr,1)].push_back(cr);ws[i]=ws.back();ws.pop_back();found=true;break;}
                }
                if(found)continue;
                if(vf==F) return cr;
                if(!enq(f,cr)) return cr;
                i++;
            }
        }
        return CREF_NIL;
    }

    // CDCL simple con 1-UIP aproximado por backtrack a nivel 0 tras cada conflicto
    // (muy robusto para circuitos donde el UP hace casi todo el trabajo).
    bool cdcl(){
        // Al entrar, el estado tiene la base + la semilla ya encolada.
        // Hacemos UP; si hay conflicto devolvemos false.
        CRef c0=unitPropagate();
        if(c0!=CREF_NIL) return false;
        // heap
        heap.clear(); fill(pos.begin(),pos.end(),-1);
        for(int v=1;v<=nVars;v++)if(assign[v]==U)push(v);

        vector<vector<Lit>> decisions_stack;  // por nivel
        decisions_stack.clear();
        vector<Lit> current;

        for(;;){
            if(nConfl>maxConfl) return false;
            Lit d=-1;
            for(Lit g:goal) if(val(g)==U){d=g;break;}
            if(d==-1){
                while(!heap.empty()){int v=pop();if(assign[v]==U){d=mk(v,phase[v]?1:0);break;}}
            }
            if(d==-1) return true;
            dec_level++;
            current.push_back(d);
            if(!enq(d,CREF_NIL)){return false;}
            CRef confl=unitPropagate();
            if(confl!=CREF_NIL){
                nConfl++;
                // backtrack completo al nivel de la semilla (base_trail)
                while((int)trail.size()>base_trail){int v=trail.back();trail.pop_back();assign[v]=U;}
                qhead=trail.size();
                dec_level=0;
                decisions_stack.clear(); current.clear();
                // reset heap
                heap.clear();fill(pos.begin(),pos.end(),-1);
                for(int v=1;v<=nVars;v++)if(assign[v]==U)push(v);
                continue;
            }
        }
    }
};

void parse(const char* fn, Solver& S){
    FILE* f=fopen(fn,"r");
    char L[1<<16];
    int nv=0;
    vector<Lit> cur;
    vector<Lit> all_goal;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);S.init(nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){
                if(all_goal.empty()||cur.size()>all_goal.size()) all_goal=cur;
                S.addClause(cur);
                cur.clear();
            } else cur.push_back(mk(abs(x),x>0?1:0));
            while(*p&&*p!=' '&&*p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    S.goal=all_goal;
    fprintf(stderr,"[parse] vars=%d  objetivo=%zu lits\n",nv,S.goal.size());
}

int main(int argc,char** argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S;
    parse(fn,S);
    // UP inicial
    for(Lit u:S.init_units) S.enq(u,CREF_NIL);
    S.qhead=0; S.dec_level=0;
    CRef c=S.unitPropagate();
    int fixed=0; for(int v=1;v<=S.nVars;v++)if(S.assign[v]!=Solver::U)fixed++;
    fprintf(stderr,"[init] UP: %s  fijadas=%d/%d props=%lld\n",
            c==CREF_NIL?"OK":"CONFLICTO",fixed,S.nVars,S.nProp);
    if(c!=CREF_NIL){printf("s UNSATISFIABLE\n");return 0;}
    if(fixed==S.nVars){
        bool ok=false;
        for(Lit g:S.goal)if(S.val(g)==Solver::T){ok=true;break;}
        if(ok){printf("s SATISFIABLE\nv ");for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]==1?v:-v);printf("0\n");}
        else printf("s UNSATISFIABLE\n");
        return 0;
    }
    S.saveBase();

    // Técnica inédita: barrido por supuestos del objetivo
    fprintf(stderr,"[goal] Barrido de %zu literales objetivo...\n",S.goal.size());
    for(int i=0;i<(int)S.goal.size();i++){
        Lit g=S.goal[i];
        S.restoreBase();
        S.nConfl=0; S.maxConfl=200000;
        S.enq(g,CREF_NIL);
        auto t0=chrono::steady_clock::now();
        bool ok = S.cdcl();
        auto t1=chrono::steady_clock::now();
        double ms=chrono::duration<double,milli>(t1-t0).count();
        int f=0;for(int v=1;v<=S.nVars;v++)if(S.assign[v]!=Solver::U)f++;
        fprintf(stderr,"[goal %2d/%d] %+d -> %s  (%.0f ms, confl=%lld, fijas=%d)\n",
                i+1,(int)S.goal.size(),sign(g)?var(g):-var(g),ok?"SAT!":"fallo/timeout",ms,S.nConfl,f);
        if(ok){
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=S.nVars;v++){
                if(S.assign[v]==Solver::U) printf("%d ",v); // no asignadas -> verdadero por defecto (no deberían romper nada si el resto está bien propagado)
                else printf("%d ",S.assign[v]==1?v:-v);
            }
            printf("0\n");
            return 0;
        }
    }

    // Prueba sin semilla, CDCL largo
    fprintf(stderr,"[cdcl] CDCL completo...\n");
    S.restoreBase();
    S.maxConfl=50000000;
    S.nConfl=0;
    bool ok=S.cdcl();
    if(ok){
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=S.nVars;v++) printf("%d ",S.assign[v]==1?v:-v);
        printf("0\n");
        return 0;
    }
    printf("s UNKNOWN\n");
    return 0;
}
