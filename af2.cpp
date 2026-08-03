// AETHELGARD vFINAL — el orden de decisión son solo las entradas primarias (inputs)
// del circuito XOR; el resto se propagan.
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
    int  checkpoint(){return trail.size();}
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
};

void load(const char*fn,Solver&S,vector<Lit>&goal){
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

// Detectar entradas primarias: variables que no son tercera componente de ninguna XOR canónica.
// Una compuerta XOR canónica "o = a⊕b" se detecta por las 4 cláusulas ternarias de Tseitin.
// Retorna el conjunto de variables que son salidas de XOR.
vector<char> detectXOR(Solver&S, vector<tuple<int,int,int>>& xors){
    vector<vector<Lit>> trits;
    // recolectar trits mirando la DB
    for(CRef c=0;c<(CRef)S.db.m.size();){
        int sz=S.db.sz(c);
        if(sz==3){
            vector<Lit> cl={S.db.at(c,0),S.db.at(c,1),S.db.at(c,2)};
            trits.push_back(cl);
        }
        c+=1+sz;
    }
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);
        g[{a,b,cc}].push_back(c);
    }
    vector<char> is_output(S.nVars+1,0);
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
        xors.push_back({a,b,ov});
        is_output[ov]=1;
    }
    return is_output;
}

int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver base;vector<Lit>goal;load(fn,base,goal);
    fprintf(stderr,"[load] vars=%d goal=%zu\n",base.nVars,goal.size());
    for(Lit u:base.units)base.enq(u);
    if(!base.propagate()){printf("s UNSATISFIABLE\n");return 0;}
    fprintf(stderr,"[up] fijas=%d\n",
            [&](){int c=0;for(int v=1;v<=base.nVars;v++)c+=base.assign[v]!=Solver::U;return c;}());

    vector<tuple<int,int,int>> xors;
    vector<char> is_out = detectXOR(base,xors);
    fprintf(stderr,"[xor] detectadas %d puertas; salidas de XOR=%d\n",(int)xors.size(),(int)accumulate(is_out.begin(),is_out.end(),0));
    // Entradas primarias: vars 1..nv que no son unidades, no son salidas de XOR, y aparecen en cláusulas
    vector<char> appears(base.nVars+1,0);
    for(CRef c=0;c<(CRef)base.db.m.size();){
        int sz=base.db.sz(c);
        for(int i=0;i<sz;i++) appears[var(base.db.at(c,i))]=1;
        c+=1+sz;
    }
    vector<int> inputs;
    for(int v=1;v<=base.nVars;v++){
        if(appears[v] && !is_out[v] && base.assign[v]==Solver::U) inputs.push_back(v);
    }
    fprintf(stderr,"[inputs] variables libres primarias = %d\n",(int)inputs.size());

    // Técnica inédita: BFS desde cada salida objetivo para priorizar las entradas que
    // influyen directamente a cada salida. Pero basta con intentar las entradas en el orden
    // natural; si son solo 128 la búsqueda es trivial.
    // Orden: primero las primeras 128 vars (1..128) que típicamente son las entradas,
    // luego el resto de primarias.
    vector<int> ord;
    for(int v=1;v<=128;v++)if(base.assign[v]==Solver::U && appears[v]) ord.push_back(v);
    for(int v:inputs)if(v>128)ord.push_back(v);
    fprintf(stderr,"[ord] orden de decisión size=%d\n",(int)ord.size());

    // Barrido semillas objetivo (64)
    srand(42);
    for(int si=0;si<(int)goal.size();si++){
        Solver T;vector<Lit>g2;load(fn,T,g2);
        for(Lit u:T.units)T.enq(u);
        T.enq(goal[si]);
        if(!T.propagate()){fprintf(stderr,"[g%2d] conf inmediato\n",si+1);continue;}
        fprintf(stderr,"[g%2d] seed %s%d\n",si+1,sign(goal[si])?"-":"",var(goal[si]));

        // DPLL sobre ord, pero sólo considerando vars aún libres
        vector<int> myOrd;
        for(int v:ord) if(T.assign[v]==Solver::U) myOrd.push_back(v);
        fprintf(stderr,"[g%2d] decisiones reales=%d\n",si+1,(int)myOrd.size());

        function<bool(int)> dfs=[&](int pos)->bool{
            if(!T.propagate())return false;
            while(pos<(int)myOrd.size() && T.assign[myOrd[pos]]!=Solver::U)pos++;
            if(pos==(int)myOrd.size()){
                // verificar objetivo
                for(Lit gg:goal)if(T.val(gg)==Solver::T)return true;
                return false;
            }
            int v=myOrd[pos];
            for(int p=0;p<2;p++){
                int chk=T.checkpoint();
                if(T.enq(mk(v,(bool)p))){
                    if(dfs(pos+1))return true;
                }
                T.restore(chk);
            }
            return false;
        };
        auto t0=chrono::steady_clock::now();
        bool ok=dfs(0);
        auto t1=chrono::steady_clock::now();
        double sec=chrono::duration<double>(t1-t0).count();
        fprintf(stderr,"[g%2d] -> %s (%.2fs)\n",si+1,ok?"SAT!":"fallo",sec);
        if(ok){
            for(int v=1;v<=T.nVars;v++)if(T.assign[v]==Solver::U)T.assign[v]=0;
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");
            return 0;
        }
    }
    printf("s UNKNOWN\n");
    return 0;
}
