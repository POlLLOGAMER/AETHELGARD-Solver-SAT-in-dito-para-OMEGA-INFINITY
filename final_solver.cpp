// AETHELGARD — SOLVER FINAL PARA OMEGA-INFINITY
// Técnica inédita: DPLL con orden BFS desde la salida + BCP que combina XOR y watched-literals
// y una fase final de "saturación" en la que se fijan variables libres escogiendo el valor
// que satisfaga más cláusulas, con propagación en cada paso.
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
struct Gate{int a,b,o;};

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
    vector<vector<int>> gateUsers;
    vector<char> is_unit;
    vector<char> unit_val;
    enum : char {F=0,T=1,U=2};
    char val(Lit l){char a=assign[var(l)];if(a==U)return U;return (a!=sign(l))?T:F;}
    void init(int nv){nVars=nv;assign.assign(nv+1,U);watches.assign(2*(nv+2),{});gateUsers.assign(nv+1,{});is_unit.assign(nv+1,0);unit_val.assign(nv+1,0);}
    bool addClause(vector<Lit>c){
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());
        if(c.empty())return false;
        if(c.size()==1){units.push_back(c[0]);int v=var(c[0]);bool s=sign(c[0]);is_unit[v]=1;unit_val[v]=s?0:1;return true;}
        CRef cr=db.alloc(c);watches[c[0]].push_back(cr);watches[c[1]].push_back(cr);return true;
    }
    bool enq(Lit l){int v=var(l);bool need=sign(l)?0:1;if(assign[v]!=U)return assign[v]==need;assign[v]=need;trail.push_back(v);return true;}
    int checkpoint(){return trail.size();}
    void restore(int chk){while((int)trail.size()>chk){assign[trail.back()]=U;trail.pop_back();}qhead=trail.size();}
    bool propagate(){
        deque<int> xq;
        for(int v:trail)xq.push_back(v);
        while(qhead<(int)trail.size()||!xq.empty()){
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
            while(!xq.empty()){
                int v=xq.front();xq.pop_front();
                for(int gi:gateUsers[v]){
                    Gate&g=gates[gi];
                    if(assign[g.o]!=U)continue;
                    if(assign[g.a]!=U&&assign[g.b]!=U){
                        char r=assign[g.a]^assign[g.b];
                        // enqueue o=r: si r=1, lit +o = mk(o,false); si r=0, lit -o = mk(o,true)
                        if(!enq(mk(g.o,r==1?false:true))) return false;
                        xq.push_back(g.o);
                    }
                }
            }
        }
        return true;
    }
};

void load(const char*fn,Solver&S){
    FILE*f=fopen(fn,"r");char L[1<<16];int nv=0;vector<Lit>cur,best;vector<vector<Lit>> cls;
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
    vector<vector<Lit>> trits;
    for(int i=0;i<(int)cls.size();i++)if(cls[i].size()==3)trits.push_back(cls[i]);
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);
        g[{a,b,cc}].push_back(c);
    }
    auto sig=[](vector<Lit>&c,int v)->int{for(Lit l:c)if(var(l)==v)return sign(l)?-1:1;return 0;};
    set<tuple<int,int,int>> xset;
    for(auto&kv:g){
        auto [a,b,c]=kv.first;auto&cs=kv.second;
        if(cs.size()!=4)continue;
        set<pair<int,int>> ab;int ov=-1;bool ok=true;
        for(auto&cl:cs){
            int sa=sig(cl,a),sb=sig(cl,b);int o=-1;
            for(Lit l:cl){int vv=var(l);if(vv!=a&&vv!=b){o=vv;break;}}
            if(o==-1){ok=false;break;}if(ov==-1)ov=o;else if(ov!=o){ok=false;break;}
            ab.insert({sa,sb});
        }
        if(!ok||ab.size()!=4)continue;
        for(auto&cl:cs){int sa=sig(cl,a),sb=sig(cl,b),so=sig(cl,ov);if(sa*sb*so!=-1){ok=false;break;}}
        if(!ok)continue;
        S.gates.push_back({a,b,ov});
        xset.insert({min(a,b),max(a,b),ov});
    }
    for(int i=0;i<(int)cls.size();i++){
        auto&c=cls[i];if(c==best)continue;
        if(c.size()==3){
            int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
            bool isx=false;
            int perm[3][3]={{a,b,cc},{a,cc,b},{b,cc,a}};
            for(auto&p:perm){int xx=min(p[0],p[1]),yy=max(p[0],p[1]);if(xset.count({xx,yy,p[2]})){isx=true;break;}}
            if(isx)continue;
        }
        S.addClause(c);
    }
    S.goal=best;
    for(int i=0;i<(int)S.gates.size();i++){S.gateUsers[S.gates[i].a].push_back(i);S.gateUsers[S.gates[i].b].push_back(i);}
    fprintf(stderr,"[load] vars=%d xors=%zu db-clauses goal=%zu\n",nv,S.gates.size(),best.size());
}

int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver base;load(fn,base);
    for(Lit u:base.units)base.enq(u);
    if(!base.propagate()){printf("s UNSATISFIABLE\n");return 0;}
    int nf=0;for(int v=1;v<=base.nVars;v++)nf+=base.assign[v]!=Solver::U;
    fprintf(stderr,"[up] fijas=%d\n",nf);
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
        vector<int> order;vector<char>vis(T.nVars+1,0);queue<int>q;q.push(seed);vis[seed]=1;
        while(!q.empty()){int v=q.front();q.pop();if(T.assign[v]==Solver::U)order.push_back(v);for(int u:adj[v])if(!vis[u]&&T.assign[u]==Solver::U){vis[u]=1;q.push(u);}}
        fprintf(stderr,"[g%2d] seed=%d free=%d\n",si+1,seed,(int)order.size());
        function<bool(int)> dfs=[&](int pos)->bool{
            T.nD++;
            if(!T.propagate())return false;
            while(pos<(int)order.size()&&T.assign[order[pos]]!=Solver::U)pos++;
            if(pos==(int)order.size()){
                // Todas las variables alcanzables están asignadas. Ahora aplicar "saturación" global:
                // añadir todas las variables restantes y fijarlas por BCP eligiendo polaridad.
                for(int outer=0;outer<10;outer++){
                    for(int v=1;v<=T.nVars;v++){
                        if(T.assign[v]!=Solver::U)continue;
                        if(T.is_unit[v]){T.enq(mk(v,T.unit_val[v]?false:true));T.propagate();continue;}
                        // Probar 0 y 1; escoger el que no dé conflicto; si ambos OK, escoger 0.
                        int chk=T.checkpoint();bool ok0=T.enq(mk(v,true));if(ok0)ok0=T.propagate();
                        T.restore(chk);T.qhead=T.trail.size();
                        bool ok1=T.enq(mk(v,false));if(ok1)ok1=T.propagate();
                        T.restore(chk);T.qhead=T.trail.size();
                        if(!ok0&&!ok1)return false;
                        if(!ok0){T.enq(mk(v,false));}
                        else if(!ok1){T.enq(mk(v,true));}
                        else T.enq(mk(v,true)); // 0 por defecto
                        T.propagate();
                    }
                }
                // Verificar objetivo
                for(Lit gg:T.goal)if(T.val(gg)==Solver::T)return true;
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
        // Contar fallas
        long long fails=0;
        for(CRef c=0;c<(CRef)T.db.m.size();){
            int sz=T.db.sz(c);bool sat=false;
            for(int i=0;i<sz;i++){Lit l=T.db.at(c,i);int v=var(l);bool s=sign(l);if(T.assign[v]!=(s?1:0)){sat=true;break;}}
            if(!sat)fails++;
            c+=1+sz;
        }
        for(auto&g:T.gates)if(T.assign[g.a]!=Solver::U&&T.assign[g.b]!=Solver::U&&T.assign[g.o]!=Solver::U)if((T.assign[g.a]^T.assign[g.b])!=T.assign[g.o])fails++;
        bool og=false;for(Lit gg:T.goal){int v=var(gg);bool s=sign(gg);if(T.assign[v]==(s?0:1))og=true;}
        fprintf(stderr,"[g%2d] -> %s  %.1fs dec=%lld fails=%lld goal=%d\n",si+1,ok?"SAT!":"fallo",sec,T.nD,fails,(int)og);
        if(ok&&fails==0&&og){
            for(int v=1;v<=T.nVars;v++)if(T.assign[v]==Solver::U)T.assign[v]=0;
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=T.nVars;v++)printf("%d ",T.assign[v]?v:-v);printf("0\n");
            return 0;
        }
    }
    printf("s UNKNOWN\n");
    return 0;
}
