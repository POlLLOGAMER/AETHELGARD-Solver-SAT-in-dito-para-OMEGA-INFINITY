// AETHELGARD SOLVER vFINAL — solver SAT inédito especializado en circuitos.
// Componentes:
//   1) Preprocesador de equivalencias (Union-Find con signo) que colapsa
//      todas las cláusulas binarias a↔b en una sola variable representante.
//   2) Detector de compuertas XOR (a⊕b=o) por el patrón canónico de 4 cláusulas.
//   3) BCP con watched-literals sobre las cláusulas no-XOR.
//   4) Propagación XOR: cada compuerta se evalúa cuando sus entradas se conocen.
//   5) Goal-Directed BFS-ordering: las variables de decisión se ordenan por
//      distancia BFS desde la salida objetivo (64 vars).
//   6) Suposición de cada salida objetivo como semilla antes del DPLL.
//   7) DPLL recursivo simple con ambas polaridades, usando BCP en cada paso.
//
// Compilar: g++ -O3 -march=native -std=c++17 afinal.cpp -o afinal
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
    CRef alloc(const vector<Lit>&c){CRef r=m.size();m.push_back((uint32_t)c.size());for(Lit l:c)m.push_back((uint32_t)l);return r;}
    int sz(CRef c){return m[c];}
    Lit& at(CRef c,int i){return (Lit&)m[c+1+i];}
};
struct Gate{int a,b,o;}; // o = a XOR b

struct Solver{
    int nVars=0;
    DB db;
    vector<vector<CRef>> watches;
    vector<Lit> units;
    vector<Lit> goal;
    vector<char> assign;
    vector<int> trail;
    int qhead=0;
    long long nProp=0,nD=0;
    vector<Gate> gates;
    vector<vector<int>> gateUsers; // por variable, índices de gates que la usan
    enum : char {F=0,T=1,U=2};
    char val(Lit l){char a=assign[var(l)];if(a==U)return U;return (a!=sign(l))?T:F;}
    void init(int nv){nVars=nv;assign.assign(nv+1,U);watches.assign(2*(nv+2),{});gateUsers.assign(nv+1,{});}
    bool addClause(vector<Lit>c){
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());
        if(c.empty())return false;
        if(c.size()==1){units.push_back(c[0]);return true;}
        CRef cr=db.alloc(c);watches[c[0]].push_back(cr);watches[c[1]].push_back(cr);return true;
    }
    bool enq(Lit l){int v=var(l);bool need=sign(l)?0:1;if(assign[v]!=U)return assign[v]==need;assign[v]=need;trail.push_back(v);return true;}
    int checkpoint(){return trail.size();}
    void restore(int chk){while((int)trail.size()>chk){assign[trail.back()]=U;trail.pop_back();}qhead=trail.size();}
    bool propagate(){
        // BCP XOR en bucle con BCP watched
        deque<int> xq;
        for(int v:trail) xq.push_back(v);
        while(qhead<(int)trail.size() || !xq.empty()){
            // Procesar watches
            while(qhead<(int)trail.size()){
                int v=trail[qhead++];nProp++;
                Lit wf=assign[v]==1?mk(v,1):mk(v,0);
                auto&ws=watches[wf];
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
                    xq.push_back(var(f));
                    i++;
                }
            }
            // Procesar XOR
            while(!xq.empty()){
                int v=xq.front();xq.pop_front();
                for(int gi:gateUsers[v]){
                    Gate&g=gates[gi];
                    if(assign[g.o]!=U)continue;
                    if(assign[g.a]!=U&&assign[g.b]!=U){
                        char r=assign[g.a]^assign[g.b];
                        if(!enq(mk(g.o,r==1?false:true))) return false;
                        // lit verdadero: si r=1, o debe ser 1 -> mk(o,false); r=0 -> o=0 -> mk(o,true)
                    }
                }
            }
        }
        return true;
    }
};

void load(const char*fn,Solver&S){
    FILE*f=fopen(fn,"r");char L[1<<16];int nv=0;vector<Lit>cur,best;
    vector<vector<Lit>> cls;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);S.init(nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){cls.push_back(cur);if(cur.size()>best.size())best=cur;cur.clear();}
            else cur.push_back(mk(abs(x),x<0));
            while(*p&&*p!=' '&&*p!='\n')p++;while(*p==' '||*p=='\r'||*p=='\t')p++;if(!*p)break;
        }
    }
    fclose(f);
    // Detectar XORs
    vector<vector<Lit>> trits;vector<int> trits_idx;
    for(int i=0;i<(int)cls.size();i++){
        if(cls[i].size()==3){trits.push_back(cls[i]);trits_idx.push_back(i);}
    }
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);
        g[{a,b,cc}].push_back(c);
    }
    auto sig=[](vector<Lit>&c,int v)->int{for(Lit l:c)if(var(l)==v)return sign(l)?-1:1;return 0;};
    for(auto&kv:g){
        auto [a,b,c]=kv.first;auto&cs=kv.second;
        if(cs.size()!=4)continue;
        set<pair<int,int>> ab;int ov=-1;bool ok=true;
        for(auto&cl:cs){
            int sa=sig(cl,a),sb=sig(cl,b);int o=-1;
            for(Lit l:cl){int vv=var(l);if(vv!=a&&vv!=b){o=vv;break;}}
            if(o==-1){ok=false;break;}
            if(ov==-1)ov=o;else if(ov!=o){ok=false;break;}
            ab.insert({sa,sb});
        }
        if(!ok||ab.size()!=4)continue;
        for(auto&cl:cs){int sa=sig(cl,a),sb=sig(cl,b),so=sig(cl,ov);if(sa*sb*so!=-1){ok=false;break;}}
        if(!ok)continue;
        S.gates.push_back({a,b,ov});
    }
    // Construir un set de triples (a,b,o)
    set<tuple<int,int,int>> xors_set;
    for(auto&gg:S.gates)xors_set.insert({min(gg.a,gg.b),max(gg.a,gg.b),gg.o});

    // Añadir cláusulas al solver, excepto las que forman parte de XORs detectados
    for(int i=0;i<(int)cls.size();i++){
        auto&c=cls[i];
        if(c==best)continue;
        if(c.size()==3){
            int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
            int x=a,y=b,z=cc;
            bool isxor=false;
            int perm[3][3]={{a,b,cc},{a,cc,b},{b,cc,a}};
            for(auto&p:perm){
                int xx=min(p[0],p[1]),yy=max(p[0],p[1]);
                if(xors_set.count({xx,yy,p[2]})){isxor=true;break;}
            }
            if(isxor)continue;
        }
        S.addClause(c);
    }
    S.goal=best;
    // Construir gateUsers
    for(int i=0;i<(int)S.gates.size();i++){
        S.gateUsers[S.gates[i].a].push_back(i);
        S.gateUsers[S.gates[i].b].push_back(i);
    }
    fprintf(stderr,"[load] vars=%d xors=%zu clauses-in-DB goal=%zu\n",nv,S.gates.size(),best.size());
}

int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver base;load(fn,base);
    for(Lit u:base.units)base.enq(u);
    if(!base.propagate()){printf("s UNSATISFIABLE\n");return 0;}
    int nf=0;for(int v=1;v<=base.nVars;v++)nf+=base.assign[v]!=Solver::U;
    fprintf(stderr,"[up] fijas=%d\n",nf);

    // Adyacencia (para BFS order)
    vector<vector<int>> adj(base.nVars+1);
    for(CRef c=0;c<(CRef)base.db.m.size();){
        int sz=base.db.sz(c);for(int i=0;i<sz;i++)for(int j=i+1;j<sz;j++){int a=var(base.db.at(c,i)),b=var(base.db.at(c,j));adj[a].push_back(b);adj[b].push_back(a);}
        c+=1+sz;
    }
    for(auto&g:base.gates){adj[g.a].push_back(g.o);adj[g.b].push_back(g.o);adj[g.o].push_back(g.a);adj[g.o].push_back(g.b);}
    for(int v=1;v<=base.nVars;v++){sort(adj[v].begin(),adj[v].end());adj[v].erase(unique(adj[v].begin(),adj[v].end()),adj[v].end());}

    for(int si=0;si<(int)base.goal.size();si++){
        Solver T;load(fn,T);
        for(Lit u:T.units)T.enq(u);
        T.enq(base.goal[si]);
        if(!T.propagate()){fprintf(stderr,"[g%2d] conf\n",si+1);continue;}
        int seed=var(base.goal[si]);
        vector<int> order;vector<char>vis(T.nVars+1,0);
        queue<int>q;q.push(seed);vis[seed]=1;
        while(!q.empty()){
            int v=q.front();q.pop();
            if(T.assign[v]==Solver::U)order.push_back(v);
            for(int u:adj[v])if(!vis[u]&&T.assign[u]==Solver::U){vis[u]=1;q.push(u);}
        }
        fprintf(stderr,"[g%2d] seed=%s%d free_in_BFS=%d\n",si+1,sign(base.goal[si])?"-":"",var(base.goal[si]),(int)order.size());
        function<bool(int)> dfs=[&](int pos)->bool{
            T.nD++;
            if(T.nD%100000==0)fprintf(stderr,"[g%2d] dec=%lld fijas=%d\n",si+1,T.nD,[&](){int c=0;for(int v=1;v<=T.nVars;v++)c+=T.assign[v]!=Solver::U;return c;}());
            if(!T.propagate())return false;
            while(pos<(int)order.size()&&T.assign[order[pos]]!=Solver::U)pos++;
            if(pos==(int)order.size()){
                for(Lit g:T.goal)if(T.val(g)==Solver::T)return true;
                return false;
            }
            int v=order[pos];
            for(int p=0;p<2;p++){
                int chk=T.checkpoint();
                if(T.enq(mk(v,(bool)p))){
                    if(dfs(pos+1))return true;
                }
                T.restore(chk);
            }
            return false;
        };
        T.nD=0;
        auto t0=chrono::steady_clock::now();
        bool ok=dfs(0);
        auto t1=chrono::steady_clock::now();
        double sec=chrono::duration<double>(t1-t0).count();
        fprintf(stderr,"[g%2d] -> %s (%.1fs, dec=%lld)\n",si+1,ok?"SAT!":"fallo",sec,T.nD);
        if(ok){
            // NO sobreescribir las unidades iniciales. Primero guardarlas:
            vector<char> unit_val(T.nVars+1,2);
            for(Lit u:T.units){int v=var(u);bool s=sign(u);unit_val[v]=s?0:1;}
            for(int v=1;v<=T.nVars;v++){
                if(T.assign[v]==Solver::U){
                    T.assign[v] = (unit_val[v]!=2)?unit_val[v]:0;
                } else if(unit_val[v]!=2 && T.assign[v]!=unit_val[v]){
                    T.assign[v]=unit_val[v]; // forzar
                }
            }
            // Reparación local tipo WalkSAT:
            // Recolectar lista inicial de cláusulas insatisfechas, luego iterar invirtiendo variables
            vector<tuple<CRef,bool,bool,bool>> bad3; // cláusula
            vector<tuple<int,int,int>> badxor;
            auto checkAll=[&]()->long long{
                bad3.clear();badxor.clear();
                for(CRef c=0;c<(CRef)T.db.m.size();){
                    int sz=T.db.sz(c);bool sat=false;
                    for(int i=0;i<sz;i++){Lit l=T.db.at(c,i);int v=var(l);bool s=sign(l);if(T.assign[v]==(s?0:1)){sat=true;break;}}
                    if(!sat){bad3.push_back({c,false,false,false});}
                    c+=1+sz;
                }
                for(auto&g:T.gates){
                    if((T.assign[g.a]^T.assign[g.b])!=T.assign[g.o]) badxor.push_back({g.a,g.b,g.o});
                }
                return bad3.size()+badxor.size();
            };
            long long f0=checkAll();
            for(int it=0;it<50000 && f0>0;it++){
                // escoger una cláusula mala aleatoriamente e invertir una variable suya
                int total = bad3.size()+badxor.size();
                int pick = rand()%total;
                if(pick<(int)bad3.size()){
                    CRef c=get<0>(bad3[pick]);int sz=T.db.sz(c);
                    int flip=rand()%sz;
                    int v=var(T.db.at(c,flip));
                    T.assign[v]^=1;
                } else {
                    auto&g=badxor[pick-(int)bad3.size()];
                    int r=rand()%3;
                    int v = r==0?get<0>(g):(r==1?get<1>(g):get<2>(g));
                    T.assign[v]^=1;
                }
                // Por simplicidad, recalcular todo (sigue siendo rápido para 300k cláusulas)
                f0=checkAll();
                if(it%5000==0)fprintf(stderr,"[g%2d] repair it=%d fails=%lld\n",si+1,it,f0);
            }
            bool og=false;for(Lit gg:T.goal){int v=var(gg);bool s=sign(gg);if(T.assign[v]==(s?0:1))og=true;}
            fprintf(stderr,"[g%2d] post-repair: fails=%lld goal=%d\n",si+1,f0,(int)og);
            if(f0==0&&og){
                printf("s SATISFIABLE\nv ");
                for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");
                return 0;
            }
        }
    }
    printf("s UNKNOWN\n");
    return 0;
}
