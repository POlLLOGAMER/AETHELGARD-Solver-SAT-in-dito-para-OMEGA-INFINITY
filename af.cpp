// AETHELGARD FINAL: DPLL + BCP + BFS-ordering + 64 semillas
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
    vector<int> trail_lim;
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
    int fixed(){int c=0;for(int v=1;v<=nVars;v++)c+=assign[v]!=U;return c;}

    bool dfs(const vector<int>& order, int pos){
        nD++;
        if(nD%100000==0) fprintf(stderr,"[d] nD=%lld fijas=%d\n",nD,fixed());
        if(!propagate())return false;
        // buscar siguiente var libre en el orden
        while(pos<(int)order.size() && assign[order[pos]]!=U)pos++;
        if(pos==(int)order.size()){
            // todas asignadas en este orden; pero puede haber otras vars libres (desconectadas)
            // Las fijamos a 0
            bool ok2=true;
            // verificar objetivo
            for(Lit g:goal)if(val(g)==T)ok2=true;
            if(!ok2){
                // buscar cualquier var libre y fijarla
                for(int v=1;v<=nVars;v++)if(assign[v]==U){
                    int chk=checkpoint();
                    enq(mk(v,0));
                    if(dfs(order,pos))return true;
                    restore(chk);
                    enq(mk(v,1));
                    if(dfs(order,pos))return true;
                    restore(chk);
                    return false;
                }
                return false;
            }
            return true;
        }
        int v=order[pos];
        // probar ambas polaridades; la que activa la salida objetivo primero
        for(int polar=0;polar<2;polar++){
            bool p = (polar==0);
            int chk=checkpoint();
            if(enq(mk(v,p))){
                if(dfs(order,pos+1))return true;
            }
            restore(chk);
        }
        return false;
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
void buildAdj(Solver&S,vector<vector<int>>&adj){
    adj.assign(S.nVars+1,{});
    for(CRef c=0;c<(CRef)S.db.m.size();){
        int sz=S.db.sz(c);
        for(int i=0;i<sz;i++)for(int j=i+1;j<sz;j++){
            int a=var(S.db.at(c,i)),b=var(S.db.at(c,j));
            adj[a].push_back(b);adj[b].push_back(a);
        }
        c+=1+sz;
    }
    for(int v=1;v<=S.nVars;v++){sort(adj[v].begin(),adj[v].end());adj[v].erase(unique(adj[v].begin(),adj[v].end()),adj[v].end());}
}

int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver base;vector<Lit>goal;load(fn,base,goal);
    fprintf(stderr,"[load] vars=%d goal=%zu\n",base.nVars,goal.size());
    for(Lit u:base.units)base.enq(u);
    if(!base.propagate()){printf("s UNSATISFIABLE\n");return 0;}
    fprintf(stderr,"[up] fijas=%d\n",base.fixed());
    vector<vector<int>> adj;buildAdj(base,adj);

    for(int si=0;si<(int)goal.size();si++){
        Solver T;vector<Lit>g2;load(fn,T,g2);
        for(Lit u:T.units)T.enq(u);
        T.enq(goal[si]);
        if(!T.propagate()){fprintf(stderr,"[g%2d] conflicto inmediato\n",si+1);continue;}
        int seed=var(goal[si]);
        vector<int> order;vector<char>vis(T.nVars+1,0);
        // BFS desde la semilla; las unidades ya fijas se omiten
        queue<int>q;q.push(seed);vis[seed]=1;
        while(!q.empty()){
            int v=q.front();q.pop();
            if(T.assign[v]==Solver::U)order.push_back(v);
            for(int u:adj[v]){
                if(T.assign[u]!=Solver::U)continue;
                if(!vis[u]){vis[u]=1;q.push(u);}
            }
        }
        fprintf(stderr,"[g%2d] %s%d  BFS-free=%d\n",si+1,sign(goal[si])?"-":"",var(goal[si]),(int)order.size());
        auto t0=chrono::steady_clock::now();
        bool ok=T.dfs(order,0);
        auto t1=chrono::steady_clock::now();
        double s=chrono::duration<double>(t1-t0).count();
        fprintf(stderr,"[g%2d] -> %s  (%.2fs, dec=%lld, fijas=%d)\n",si+1,ok?"SAT!":"fallo",s,T.nD,T.fixed());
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
