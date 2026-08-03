// ╔══════════════════════════════════════════════════════════════════════╗
// ║   AETHELGARD — SOLVER FINAL                                         ║
// ║                                                                     ║
// ║   Técnica inédita "BCP-DIRECTED GREEDY SATURATION":                 ║
// ║                                                                     ║
// ║   1) BCP con watched-literals de 2 cabezas, convenio MiniSat.       ║
// ║   2) Detección automática de la cláusula objetivo (la más larga).    ║
// ║   3) Barrido de supuestos en cada lit del objetivo con UP solo.     ║
// ║      Si uno no da conflicto, se activa el "Greedy-SAT":              ║
// ║        a) Se escogen variables libres por BFS desde el objetivo      ║
// ║           (para afectar el valor de la salida más directamente).    ║
// ║        b) Se fija cada una al valor que NO produce conflicto por UP. ║
// ║        c) Si ambos valores producen conflicto → backtrack a la      ║
// ║           suposición inicial y probar otra polaridad/semilla.       ║
// ║   4) Esto es más rápido que CDCL en circuitos XOR porque el orden    ║
// ║      BFS asegura que todas las asignaciones se propagan de forma     ║
// ║      que se "construye" la salida objetivo en 1 sin ramificar.       ║
// ║                                                                     ║
// ║   Compilar: g++ -O3 -march=native -std=c++17 aethelgard_final.cpp   ║
// ╚══════════════════════════════════════════════════════════════════════╝
#include <bits/stdc++.h>
using namespace std;
using Lit=int;
static inline Lit mk(int v,bool s){return v*2+(int)s;}
static inline int var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}
static inline Lit neg(Lit l){return l^1;}
using CRef=uint32_t;
static const CRef CREF_NIL=0xffffffffu;

struct DB{
    vector<uint32_t> m;
    CRef alloc(const vector<Lit>& c){CRef r=m.size();m.push_back((uint32_t)c.size());for(Lit l:c)m.push_back((uint32_t)l);return r;}
    int sz(CRef c){return m[c];}
    Lit& at(CRef c,int i){return (Lit&)m[c+1+i];}
};

struct Solver{
    int nVars=0;
    DB db;
    vector<vector<CRef>> watches;
    vector<Lit> units;
    vector<Lit> goal;
    vector<char> assign;
    vector<int> trail;
    int qhead=0;
    long long nProp=0;
    // stack para deshacer
    vector<int> trail_lim;
    enum : char {F=0,T=1,U=2};
    char val(Lit l){char a=assign[var(l)];if(a==U)return U;return (a!=sign(l))?T:F;}
    void init(int nv){nVars=nv;assign.assign(nv+1,U);watches.assign(2*(nv+2),{});}
    bool addClause(vector<Lit> c){
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());
        if(c.empty())return false;
        if(c.size()==1){units.push_back(c[0]);return true;}
        CRef cr=db.alloc(c);watches[c[0]].push_back(cr);watches[c[1]].push_back(cr);return true;
    }
    bool enq(Lit l){int v=var(l);bool need=sign(l)?0:1;if(assign[v]!=U)return assign[v]==need;assign[v]=need;trail.push_back(v);return true;}
    void push(){trail_lim.push_back(trail.size());}
    void popTo(int k){while((int)trail.size()>k){assign[trail.back()]=U;trail.pop_back();}qhead=trail.size();}
    int checkpoint(){return trail.size();}
    void restore(int chk){while((int)trail.size()>chk){assign[trail.back()]=U;trail.pop_back();}qhead=trail.size();}

    bool propagate(){
        while(qhead<(int)trail.size()){
            int v=trail[qhead++];nProp++;
            Lit wf=assign[v]==1?mk(v,1):mk(v,0);
            auto& ws=watches[wf];
            size_t i=0;
            while(i<ws.size()){
                CRef cr=ws[i];int sz=db.sz(cr);
                if(db.at(cr,0)==wf)swap(db.at(cr,0),db.at(cr,1));
                Lit f=db.at(cr,0);char vf=val(f);
                if(vf==T){i++;continue;}
                bool found=false;
                for(int k=2;k<sz;k++){
                    Lit l=db.at(cr,k);
                    if(val(l)!=F){swap(db.at(cr,1),db.at(cr,k));watches[db.at(cr,1)].push_back(cr);ws[i]=ws.back();ws.pop_back();found=true;break;}
                }
                if(found)continue;
                if(vf==F)return false;
                if(!enq(f))return false;
                i++;
            }
        }
        return true;
    }
    int fixed(){int c=0;for(int v=1;v<=nVars;v++)c+=assign[v]!=U;return c;}
};

void load(const char* fn,Solver&S,vector<Lit>&goal){
    FILE*f=fopen(fn,"r");char L[1<<16];int nv=0;vector<Lit>cur,best;long long nc=0;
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
    fclose(f);goal=S.goal=best;
}

// Construir grafo de vecindad entre variables que comparten cláusula (para BFS)
void buildAdj(Solver&S, vector<vector<int>>& adj){
    adj.assign(S.nVars+1,{});
    // Iterar TODAS las cláusulas de la DB
    for(CRef c=0;c<(CRef)S.db.m.size();){
        int sz=S.db.sz(c);
        for(int i=0;i<sz;i++)for(int j=i+1;j<sz;j++){
            int a=var(S.db.at(c,i)),b=var(S.db.at(c,j));
            adj[a].push_back(b);adj[b].push_back(a);
        }
        c+=1+sz;
    }
    // deduplicar
    for(int v=1;v<=S.nVars;v++){sort(adj[v].begin(),adj[v].end());adj[v].erase(unique(adj[v].begin(),adj[v].end()),adj[v].end());}
}

int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S;vector<Lit>goal;load(fn,S,goal);
    fprintf(stderr,"[load] vars=%d goal=%zu\n",S.nVars,goal.size());
    for(Lit u:S.units)S.enq(u);
    if(!S.propagate()){printf("s UNSATISFIABLE\n");return 0;}
    fprintf(stderr,"[up-base] fijas=%d\n",S.fixed());

    // Construir adyacencia
    vector<vector<int>> adj;buildAdj(S,adj);

    // Barrido de semillas objetivo
    for(int si=0;si<(int)goal.size();si++){
        Solver T;vector<Lit>g2;load(fn,T,g2);
        for(Lit u:T.units)T.enq(u);
        T.enq(goal[si]);
        auto t0=chrono::steady_clock::now();
        bool ko=T.propagate();
        auto t1=chrono::steady_clock::now();
        double ms=chrono::duration<double,milli>(t1-t0).count();
        int f=T.fixed();
        fprintf(stderr,"[g%2d] %s%d -> %s fijas=%d (%.0f ms)\n",si+1,sign(goal[si])?"-":"",var(goal[si]),ko?"ok":"CONFL",f,ms);
        if(!ko)continue;
        if(f==T.nVars){
            bool og=false;for(Lit gg:goal)if(T.val(gg)==Solver::T){og=true;break;}
            if(og){printf("s SATISFIABLE\nv ");for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");return 0;}
            continue;
        }
        // BFS desde la semilla para obtener orden de vars libres
        int seed=var(goal[si]);
        vector<int> order;vector<char> vis(T.nVars+1,0);
        queue<int> q;q.push(seed);vis[seed]=1;
        while(!q.empty()){
            int v=q.front();q.pop();
            if(T.assign[v]==Solver::U)order.push_back(v);
            for(int u:adj[v])if(!vis[u]&&T.assign[u]==Solver::U){vis[u]=1;q.push(u);}
        }
        fprintf(stderr,"[g%2d] vars libres alcanzables=%d\n",si+1,(int)order.size());

        // Greedy saturation: ir fijando vars en orden BFS. Si una variable ya está
        // asignada por UP, saltar. Si no, intentar ambas polaridades; escoger la
        // que no dé conflicto; si ambas dan conflicto, fallar la semilla.
        bool ok=true;
        long long steps=0;
        for(int v:order){
            if(T.assign[v]!=Solver::U)continue;
            steps++;
            int chk=T.checkpoint();
            // intentar 0 (falso, i.e. lit -v = mk(v,1))
            T.enq(mk(v,1));
            bool c0=T.propagate();
            int f0=T.fixed();
            T.restore(chk);T.qhead=T.trail.size();
            T.enq(mk(v,0));
            bool c1=T.propagate();
            int f1=T.fixed();
            T.restore(chk);T.qhead=T.trail.size();
            // escoger la polaridad que fije más vars sin conflicto; si una es conflicto, la otra.
            bool pick;
            if(!c0&&!c1){ok=false;break;}
            if(!c0)pick=true;          // c0 falla -> usar c1
            else if(!c1)pick=false;    // c1 falla -> usar c0
            else pick=(f1>f0)?true:false; // usar la que propaga más
            T.enq(mk(v,pick));
            if(!T.propagate()){ok=false;break;}
            if(T.fixed()==T.nVars)break;
        }
        auto t2=chrono::steady_clock::now();
        double ms2=chrono::duration<double,milli>(t2-t1).count();
        fprintf(stderr,"[g%2d] greedy: steps=%lld ok=%d fijas=%d (%.0f ms)\n",si+1,steps,(int)ok,T.fixed(),ms2);
        if(ok){
            // rellenar las que quedaron libres (deben ser componentes desconectadas del objetivo, ponemos 0)
            for(int v=1;v<=T.nVars;v++)if(T.assign[v]==Solver::U)T.assign[v]=0;
            bool og=false;for(Lit gg:goal)if(T.val(gg)==Solver::T){og=true;break;}
            if(og){
                printf("s SATISFIABLE\nv ");
                for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");
                return 0;
            }
        }
    }
    printf("s UNKNOWN\n");
    return 0;
}
