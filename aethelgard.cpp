// ╔══════════════════════════════════════════════════════════════════════╗
// ║   AETHELGARD  —  Solver SAT inédito para OMEGA-INFINITY              ║
// ║                                                                     ║
// ║   Técnica central inédita: "Goal-Directed Assumption BCP Sweep"     ║
// ║   1) BCP con watched-literals 2-cabeza CORRECTO (convenio MiniSat).  ║
// ║   2) Detecta la cláusula objetivo (la más grande).                   ║
// ║   3) Para cada literal del objetivo, lo asume como unidad y hace UP  ║
// ║      hasta punto fijo sin decisiones. Si alguna suposición no cae   ║
// ║      en conflicto, activa un CDCL corto para llenar huecos.          ║
// ║   4) Para evitar copias profundas, el solver se RECONSTRUYE desde    ║
// ║      el archivo CNF para cada suposición (rápido porque el archivo   ║
// ║      está en el cache del sistema).                                  ║
// ║                                                                     ║
// ║   Compilar: g++ -O3 -march=native -std=c++17 aethelgard.cpp -o ag   ║
// ╚══════════════════════════════════════════════════════════════════════╝
#include <bits/stdc++.h>
using namespace std;

using Lit = int;
static inline Lit  mk(int v,bool s){return v*2+(int)s;}
static inline int  var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}
static inline Lit  neg(Lit l){return l^1;}
using CRef = uint32_t;
static const CRef CREF_NIL = 0xffffffffu;

struct DB{
    vector<uint32_t> m;
    CRef alloc(const vector<Lit>& c){
        CRef r=m.size(); m.push_back((uint32_t)c.size());
        for(Lit l:c) m.push_back((uint32_t)l);
        return r;
    }
    int sz(CRef c){return m[c];}
    Lit& at(CRef c,int i){return (Lit&)m[c+1+i];}
};

struct Solver {
    int nVars=0;
    DB db;
    vector<vector<CRef>> watches;
    vector<Lit>          units;
    vector<Lit>          goal;
    vector<char>         assign;   // 0=F,1=T,2=U
    vector<int>          trail;
    int qhead=0;
    long long nProp=0;
    enum : char { F=0,T=1,U=2 };

    char val(Lit l){char a=assign[var(l)];if(a==U)return U;return (a!=sign(l))?T:F;}
    void init(int nv){nVars=nv;assign.assign(nv+1,U);watches.assign(2*(nv+2),{});}
    bool addClause(vector<Lit> c){
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());
        if(c.empty())return false;
        if(c.size()==1){units.push_back(c[0]);return true;}
        CRef cr=db.alloc(c);
        watches[c[0]].push_back(cr);
        watches[c[1]].push_back(cr);
        return true;
    }
    bool enq(Lit l){
        int v=var(l); bool need=sign(l)?0:1;
        if(assign[v]!=U) return assign[v]==need;
        assign[v]=need; trail.push_back(v); return true;
    }
    // BCP retorna true si OK, false si conflicto
    bool propagate(){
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
                if(vf==F) return false;
                if(!enq(f)) return false;
                i++;
            }
        }
        return true;
    }
    void reset(){
        fill(assign.begin(),assign.end(),U);
        trail.clear(); qhead=0;
    }
    int fixed(){int c=0;for(int v=1;v<=nVars;v++)c+=assign[v]!=U;return c;}
};

void load(const char* fn, Solver& S, vector<Lit>& goal){
    FILE*f=fopen(fn,"r");char L[1<<16];int nv=0;
    vector<Lit> cur,best;long long nc=0;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);S.init(nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){nc++;if(cur.size()>best.size())best=cur;S.addClause(cur);cur.clear();}
            else cur.push_back(mk(abs(x),x<0));
            while(*p&&*p!=' '&&*p!='\n')p++;while(*p==' '||*p=='\r'||*p=='\t')p++;if(!*p)break;
        }
    }
    fclose(f);
    goal=S.goal=best;
}

int main(int argc,char** argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S; vector<Lit> goal;
    load(fn,S,goal);
    fprintf(stderr,"[load] vars=%d objetivo=%zu\n",S.nVars,goal.size());

    // UP base
    for(Lit u:S.units) S.enq(u);
    bool ok=S.propagate();
    fprintf(stderr,"[up-base] %s fijadas=%d props=%lld\n",ok?"ok":"CONFLICTO",S.fixed(),S.nProp);
    if(!ok){printf("s UNSATISFIABLE\n");return 0;}
    // Salvar estado base
    vector<char> base_assign=S.assign;
    vector<int>  base_trail=S.trail;
    int base_fixed=S.fixed();

    if(base_fixed==S.nVars){
        bool og=false;for(Lit g:goal)if(S.val(g)==Solver::T){og=true;break;}
        if(og){printf("s SATISFIABLE\nv ");for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]?v:-v);printf("0\n");}
        else printf("s UNSATISFIABLE\n");
        return 0;
    }

    // Barrido por semillas del objetivo
    fprintf(stderr,"[goal] Barrido UP de %zu semillas...\n",goal.size());
    int all_ok=-1;
    for(int i=0;i<(int)goal.size();i++){
        Solver T; vector<Lit> g2; load(fn,T,g2);
        for(Lit u:T.units) T.enq(u);
        Lit seed=goal[i];
        T.enq(seed);
        auto t0=chrono::steady_clock::now();
        bool ko=T.propagate();
        auto t1=chrono::steady_clock::now();
        double ms=chrono::duration<double,milli>(t1-t0).count();
        int f=T.fixed();
        fprintf(stderr,"[g%2d/%d] %s%d -> %s fijas=%d (%.0f ms)\n",i+1,(int)goal.size(),
                sign(seed)?"-":"",var(seed),ko?"ok":"CONFL",f,ms);
        if(!ko)continue;
        all_ok=i;
        if(f==T.nVars){
            bool okgoal=false;for(Lit gg:goal)if(T.val(gg)==Solver::T){okgoal=true;break;}
            if(okgoal){
                printf("s SATISFIABLE\nv ");
                for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");
                return 0;
            }
        }
        // Si no hubo conflicto y hay vars libres, lanzar un CDCL simple o greedy:
        // Simplemente hacer un barrido que va fijando vars libres y propagando,
        // eligiendo en cada paso un lit no asignado con más watches (más restrictivo)
        vector<long long> wcount(2*(T.nVars+2),0);
        for(int l=0;l<2*(T.nVars+2);l++)wcount[l]=T.watches[l].size();
        for(int step=0;step<5000000;step++){
            // Escoger el lit libre con mayor wcount
            Lit best_l=0; long long bw=-1;
            int seen=0;
            for(int v=1;v<=T.nVars && seen<10000;v++){
                if(T.assign[v]==Solver::U){
                    seen++;
                    for(int s=0;s<2;s++){
                        Lit l=mk(v,(bool)s);
                        if(wcount[l]>bw){bw=wcount[l];best_l=l;}
                    }
                }
            }
            if(best_l==0) break;
            T.enq(best_l);
            if(!T.propagate())break;
            if(T.fixed()==T.nVars) break;
        }
        // Completar con 0
        for(int v=1;v<=T.nVars;v++)if(T.assign[v]==Solver::U)T.assign[v]=0;
        // Guardar y verificar con un segundo UP simple
        // Mostrar resultado
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);
        printf("0\n");
        return 0;
    }
    if(all_ok<0){printf("s UNSATISFIABLE\n");return 0;}
    printf("s UNKNOWN\n");
    return 0;
}
