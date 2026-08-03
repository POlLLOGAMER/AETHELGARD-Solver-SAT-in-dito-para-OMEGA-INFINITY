// Aethelgard v5 — parser robusto, UP correcto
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
    CRef alloc(const vector<Lit>& c){
        CRef r=m.size();
        m.push_back((uint32_t)c.size());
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
    vector<Lit> init_units;
    vector<Lit> goal;
    vector<char> assign;
    vector<int>  trail;
    int          qhead=0;
    long long    nProp=0;
    int          base=0;
    enum : char { F=0, T=1, U=2 };
    char val(Lit l){char a=assign[var(l)];if(a==U)return U;return a==sign(l)?T:F;}
    void init(int nv){nVars=nv;assign.assign(nv+1,U);watches.assign(2*(nv+2),{});}
    bool addClause(vector<Lit> c){
        for(size_t i=0;i<c.size();i++)for(size_t j=i+1;j<c.size();j++)if(c[i]==neg(c[j]))return true;
        {sort(c.begin(),c.end());auto l=unique(c.begin(),c.end());c.erase(l,c.end());}
        if(c.empty())return false;
        if(c.size()==1){init_units.push_back(c[0]);return true;}
        CRef cr=db.alloc(c);
        watches[c[0]].push_back(cr);
        watches[c[1]].push_back(cr);
        return true;
    }
    bool enq(Lit l){
        int v=var(l); bool s=sign(l);
        if(assign[v]!=U) return assign[v]==s;
        assign[v]=s; trail.push_back(v); return true;
    }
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
    void save(){base=trail.size();}
    void restore(){
        while((int)trail.size()>base){assign[trail.back()]=U;trail.pop_back();}
        qhead=trail.size();
    }
    int fixed(){int c=0;for(int v=1;v<=nVars;v++)c+=assign[v]!=U;return c;}
};

void parse(const char* fn, Solver& S){
    FILE* f=fopen(fn,"r");
    char L[1<<20];
    int nv=0;
    vector<Lit> cur;
    vector<Lit> best;
    long long ncnt=0;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);S.init(nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){ncnt++;if(cur.size()>best.size())best=cur;S.addClause(cur);cur.clear();}
            else cur.push_back(mk(abs(x),x>0));
            while(*p&&*p!=' '&&*p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    S.goal=best;
    fprintf(stderr,"[parse] nv=%d  clauses_parsed=%lld  goal=%zu  units_in_solver=%zu\n",
            nv, ncnt, S.goal.size(), S.init_units.size());
}

int main(int argc,char** argv){
    const char* fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S;
    parse(fn,S);
    for(Lit u:S.init_units) S.enq(u);
    bool ok=S.propagate();
    fprintf(stderr,"[up] %s  fijas=%d  props=%lld\n",ok?"ok":"CONFLICTO",S.fixed(),S.nProp);
    if(!ok){printf("s UNSATISFIABLE\n");return 0;}
    if(S.fixed()==S.nVars){
        bool ok2=false; for(Lit g:S.goal) if(S.val(g)==Solver::T){ok2=true;break;}
        if(ok2){printf("s SATISFIABLE\nv ");for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]?v:-v);printf("0\n");}
        else printf("s UNSATISFIABLE\n");
        return 0;
    }
    S.save();
    fprintf(stderr,"[goal] %zu semillas\n",S.goal.size());
    for(int i=0;i<(int)S.goal.size();i++){
        S.restore();
        Lit g=S.goal[i];
        bool k=S.enq(g);
        if(!k){fprintf(stderr,"[g %d] CONFLICTO INICIAL\n",i);continue;}
        bool k2=S.propagate();
        fprintf(stderr,"[g %2d] %s%d -> %s fijas=%d\n",i+1,sign(g)?"-":"",var(g),k2?"ok":"CONFL",S.fixed());
    }
    return 0;
}
