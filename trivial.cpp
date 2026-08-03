// Solver trivial pero correcto para circuito XOR:
// 1) Detecta todas las compuertas XOR o=a^b.
// 2) Identifica entradas (no son salidas de ninguna XOR, no son unidades).
// 3) Asigna entradas a 0, evalúa el circuito topológicamente.
// 4) Si ninguna salida es 1, cambia una entrada (la primera) a 1.
#include <bits/stdc++.h>
using namespace std;
using Lit=int;
static inline Lit mk(int v,bool s){return v*2+(int)s;}
static inline int var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}

struct Gate{int a,b,o;};
int main(int argc,char**argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    FILE*f=fopen(fn,"r");char L[1<<16];int nv=0;
    vector<Lit>cur,best;
    vector<vector<Lit>> cls;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){cls.push_back(cur);if(cur.size()>best.size())best=cur;cur.clear();}
            else cur.push_back(mk(abs(x),x<0));
            while(*p&&*p!=' '&&*p!='\n')p++;while(*p==' '||*p=='\r'||*p=='\t')p++;if(!*p)break;
        }
    }
    fclose(f);
    vector<char> fix(nv+1,2);
    // Detectar unidades
    for(auto&c:cls)if(c.size()==1){int v=var(c[0]);fix[v]=sign(c[0])?0:1;}
    // Detectar XORs
    vector<vector<Lit>> trits;for(auto&c:cls)if(c.size()==3)trits.push_back(c);
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits){int a=var(c[0]),b=var(c[1]),cc=var(c[2]);if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);g[{a,b,cc}].push_back(c);}
    auto sig=[](vector<Lit>&c,int v)->int{for(Lit l:c)if(var(l)==v)return sign(l)?-1:1;return 0;};
    vector<Gate> gates;vector<char> isout(nv+1,0);
    for(auto&kv:g){
        auto [a,b,c]=kv.first;auto&cs=kv.second;
        if(cs.size()!=4)continue;
        set<pair<int,int>> ab;int ov=-1;bool ok=true;
        for(auto&cl:cs){int sa=sig(cl,a),sb=sig(cl,b);int o=-1;for(Lit l:cl){int vv=var(l);if(vv!=a&&vv!=b){o=vv;break;}}if(o==-1){ok=false;break;}if(ov==-1)ov=o;else if(ov!=o){ok=false;break;}ab.insert({sa,sb});}
        if(!ok||ab.size()!=4)continue;
        for(auto&cl:cs){int sa=sig(cl,a),sb=sig(cl,b),so=sig(cl,ov);if(sa*sb*so!=-1){ok=false;break;}}
        if(!ok)continue;
        gates.push_back({a,b,ov});isout[ov]=1;
    }
    // Entradas
    vector<int> inputs;
    for(int v=1;v<=nv;v++)if(!isout[v]&&fix[v]==2)inputs.push_back(v);
    vector<int> outs;for(Lit l:best)outs.push_back(var(l));
    fprintf(stderr,"[i] vars=%d xors=%zu inputs=%zu outs=%zu\n",nv,gates.size(),inputs.size(),outs.size());
    // Evaluar
    vector<char> val(nv+1,2);
    for(int v=1;v<=nv;v++)if(fix[v]!=2)val[v]=fix[v];
    // Inicialmente entradas = 0
    for(int v:inputs)val[v]=0;
    // topo sort
    vector<int> indeg(nv+1,0);vector<vector<int>> users(nv+1);
    for(auto&g:gates){users[g.a].push_back(g.o);users[g.b].push_back(g.o);indeg[g.o]=2;}
    // Contar cuántos inputs ya fijados
    deque<int> q;
    auto eval=[&](){
        fill(indeg.begin(),indeg.end(),0);for(auto&g:gates)indeg[g.o]=2;
        for(auto&g:gates){if(val[g.a]!=2)indeg[g.o]--;if(val[g.b]!=2)indeg[g.o]--;}
        for(int v=1;v<=nv;v++)if(indeg[v]==0&&val[v]==2&&isout[v])q.push_back(v);
        while(!q.empty()){
            int o=q.front();q.pop_front();if(val[o]!=2)continue;
            Gate* gg=nullptr;for(auto&g:gates)if(g.o==o){gg=&g;break;}if(!gg)continue;
            if(val[gg->a]==2||val[gg->b]==2)continue;
            val[o]=val[gg->a]^val[gg->b];
            for(int u:users[o]){indeg[u]--;if(indeg[u]==0)q.push_back(u);}
        }
    };
    eval();
    // Verificar objetivo
    auto checkGoal=[&]()->bool{for(int o:outs)if(val[o]==1)return true;return false;};
    if(!checkGoal()){
        // activar la primera entrada
        val[inputs[0]]=1;eval();
    }
    // Rellenar cualquier var no evaluada con 0
    for(int v=1;v<=nv;v++)if(val[v]==2)val[v]=0;
    bool ok=checkGoal();
    fprintf(stderr,"[i] goal=%d\n",(int)ok);
    // Verificar todas las cláusulas
    long long fails=0;
    for(auto&c:cls){
        bool sat=false;
        for(Lit l:c){int v=var(l);bool s=sign(l);if(val[v]==(s?0:1)){sat=true;break;}}
        if(!sat)fails++;
    }
    fprintf(stderr,"[i] fails=%lld\n",fails);
    if(fails==0){
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=nv;v++)printf("%d ",val[v]?v:-v);printf("0\n");
    } else printf("s UNKNOWN (%lld fails)\n",fails);
    return 0;
}
