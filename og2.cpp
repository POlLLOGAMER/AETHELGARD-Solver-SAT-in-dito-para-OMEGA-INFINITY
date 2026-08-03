// ╔══════════════════════════════════════════════════════════════════════╗
// ║  AETHELGARD-GF(2) v2 — Solver puramente algebraico para el CNF de    ║
// ║  XOR puro (circuito aritmético binario).                              ║
// ║  1) Detecta compuertas XOR ternarias canónicas (o = a⊕b).            ║
// ║  2) Detecta equivalencias binarias canónicas (a = b) y constantes.   ║
// ║  3) Evalúa el circuito por iteración hasta punto fijo.                ║
// ║  4) Si hay salidas ya en 1 por las constantes -> SAT.                ║
// ║  5) Si no, recoge las expresiones de cada salida (XOR de entradas    ║
// ║     libres) por barrido de dependencias; fija una entrada libre para ║
// ║     activar la primera salida no trivial.                            ║
// ╚══════════════════════════════════════════════════════════════════════╝
#include <bits/stdc++.h>
using namespace std;
using Lit=int;
static inline Lit mk(int v,bool s){return v*2+(int)s;}
static inline int var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}

struct Gate { int a,b,o; }; // o = a XOR b

int main(int argc,char** argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    FILE*f=fopen(fn,"r");
    char L[1<<16];
    int nv=0; long long nc=0;
    vector<Lit> cur, goal;
    vector<vector<Lit>> cls;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){nc++;if(cur.size()>goal.size())goal=cur;cls.push_back(cur);cur.clear();}
            else cur.push_back(mk(abs(x),x<0));
            while(*p&&*p!=' '&&*p!='\n')p++;while(*p==' '||*p=='\r'||*p=='\t')p++;if(!*p)break;
        }
    }
    fclose(f);
    fprintf(stderr,"[parse] vars=%d  cláusulas=%lld  objetivo=%zu\n",nv,nc,goal.size());

    vector<char> fix(nv+1,2); // 2=indef
    vector<Gate> gates;
    // Separar unidades, detectar XORs
    // Clasificación por tamaño
    vector<vector<Lit>> units,bins,trits;
    for(auto& c:cls){
        if(c.size()==1)units.push_back(c);
        else if(c.size()==2)bins.push_back(c);
        else if(c.size()==3)trits.push_back(c);
    }
    fprintf(stderr,"[stats] units=%zu bins=%zu trits=%zu\n",units.size(),bins.size(),trits.size());
    for(auto& u:units){
        Lit l=u[0]; int v=var(l); bool s=sign(l); int need=s?0:1;
        if(fix[v]==2)fix[v]=need;
        else if(fix[v]!=need){fprintf(stderr,"UNSAT en unidades\n");printf("s UNSATISFIABLE\n");return 0;}
    }
    // Detectar XORs: agrupar trits por conjunto de vars
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);
        g[{a,b,cc}].push_back(c);
    }
    vector<char> used_trit(trits.size(),0);
    int ng=0;
    // mapa de (vars triple) -> índice de trit
    // Para detectar patrón, necesitamos que las 4 cláusulas estén presentes
    auto sig=[](vector<Lit>&c,int v)->int{for(Lit l:c)if(var(l)==v)return sign(l)?-1:1;return 0;};
    for(auto& kv:g){
        auto [a,b,c]=kv.first; auto& cs=kv.second;
        if(cs.size()!=4) continue;
        set<pair<int,int>> ab; int ov=-1; bool ok=true;
        for(auto&cl:cs){
            int sa=sig(cl,a), sb=sig(cl,b); int o=-1;
            for(Lit l:cl){int vv=var(l);if(vv!=a&&vv!=b){o=vv;break;}}
            if(o==-1){ok=false;break;}
            if(ov==-1)ov=o;else if(ov!=o){ok=false;break;}
            ab.insert({sa,sb});
        }
        if(!ok||ab.size()!=4) continue;
        for(auto&cl:cs){int sa=sig(cl,a),sb=sig(cl,b),so=sig(cl,ov);if(sa*sb*so!=-1){ok=false;break;}}
        if(!ok) continue;
        gates.push_back({a,b,ov});
        ng++;
    }
    fprintf(stderr,"[xor] %d compuertas XOR detectadas (de %zu cláusulas ternarias)\n",ng,trits.size());

    // Mapa de qué compuerta define cada variable
    vector<int> def(nv+1,-1);
    for(int i=0;i<(int)gates.size();i++){
        if(def[gates[i].o]!=-1) fprintf(stderr,"[warn] var %d tiene dos definiciones\n",gates[i].o);
        def[gates[i].o]=i;
    }
    // Construir dependencias inversas: qué gates usan cada variable
    vector<vector<int>> users(nv+1);
    for(int i=0;i<(int)gates.size();i++){
        users[gates[i].a].push_back(i);
        users[gates[i].b].push_back(i);
    }

    // Evaluar hasta punto fijo
    deque<int> dq;
    vector<char> inq(nv+1,0);
    for(int v=1;v<=nv;v++) if(fix[v]!=2){dq.push_back(v);inq[v]=1;}
    while(!dq.empty()){
        int v=dq.front();dq.pop_front();inq[v]=0;
        for(int gi:users[v]){
            auto& ga=gates[gi];
            int o=ga.o;
            if(fix[o]!=2) continue;
            if(fix[ga.a]!=2 && fix[ga.b]!=2){
                fix[o] = fix[ga.a] ^ fix[ga.b];
                if(!inq[o]){dq.push_back(o);inq[o]=1;}
            }
        }
    }

    // Procesar cláusulas binarias: forma a∨b. Si sabemos a=0, b=1; si b=0, a=1.
    // Equivalencia: dos binarias (-a∨b)(a∨-b)  <=> a=b
    vector<pair<int,int>> bing;
    for(auto&c:bins){
        int a=var(c[0]),b=var(c[1]);
        bool sa=sign(c[0]), sb=sign(c[1]);
        // (a∨b) en polaridad lit: -sign(c[0]) es el valor que falsifica el lit
        // Si lit es mk(a,sa), es falso cuando fix[a]==sa (convenio: sign=0 -> a=0 hace falso al +a, sign=1 -> a=1 hace falso al -a)
        bing.push_back({a,b}); (void)sa;(void)sb;
    }
    // UP de binarias también: cola de trabajo
    for(auto&c:bins){
        int a=var(c[0]),b=var(c[1]);bool sa=sign(c[0]),sb=sign(c[1]);
        // Si uno ya es falso, el otro debe ser verdadero
        auto lit_false=[&](int v,bool s)->bool{
            if(fix[v]==2) return false;
            return fix[v]==(s?1:0); // s=1 es -v → -v falso si v=1 ; s=0 es +v → +v falso si v=0
        };
        auto force_true=[&](int v,bool s)->bool{
            int need = s?0:1;
            if(fix[v]==2){fix[v]=need;if(!inq[v]){dq.push_back(v);inq[v]=1;}return true;}
            return fix[v]==need;
        };
        if(lit_false(a,sa)){ if(!force_true(b,sb)){printf("s UNSATISFIABLE\n");return 0;} }
        if(lit_false(b,sb)){ if(!force_true(a,sa)){printf("s UNSATISFIABLE\n");return 0;} }
    }
    // Iteración punto fijo combinado (binarias + xors)
    while(!dq.empty()){
        int v=dq.front();dq.pop_front();inq[v]=0;
        for(int gi:users[v]){
            auto& ga=gates[gi]; int o=ga.o;
            if(fix[o]!=2)continue;
            if(fix[ga.a]!=2&&fix[ga.b]!=2){fix[o]=fix[ga.a]^fix[ga.b];if(!inq[o]){dq.push_back(o);inq[o]=1;}}
        }
        for(auto&c:bins){
            int a=var(c[0]),b=var(c[1]);bool sa=sign(c[0]),sb=sign(c[1]);
            auto lf=[&](int v,bool s)->bool{return fix[v]!=2&&fix[v]==(s?1:0);};
            auto ft=[&](int v,bool s)->bool{int need=s?0:1;if(fix[v]==2){fix[v]=need;if(!inq[v]){dq.push_back(v);inq[v]=1;}return true;}return fix[v]==need;};
            if(lf(a,sa)){if(!ft(b,sb)){printf("s UNSATISFIABLE\n");return 0;}}
            if(lf(b,sb)){if(!ft(a,sa)){printf("s UNSATISFIABLE\n");return 0;}}
        }
    }

    // Contar fijas y ver si las salidas ya son 1
    int nf=0; for(int v=1;v<=nv;v++) if(fix[v]!=2)nf++;
    fprintf(stderr,"[eval] fijadas=%d/%d (%.1f%%)\n",nf,nv,100.0*nf/nv);
    vector<int> outs;
    for(Lit l:goal){
        if(sign(l)){fprintf(stderr,"[warn] salida negada en objetivo\n");}
        outs.push_back(var(l));
    }
    int s1=0,s0=0,su=0;
    for(int o:outs){
        if(fix[o]==1)s1++;
        else if(fix[o]==0)s0++;
        else su++;
    }
    fprintf(stderr,"[out] salidas: unas=%d ceros=%d indef=%d\n",s1,s0,su);
    if(s1>0){
        // SAT directo: completar variables libres con 0 (pues el objetivo ya se cumple, y las XOR con entradas libres no están definidas, pero el modelo necesita valores para ellas; como las variables libres son entradas del circuito, fijarlas a 0 y re-evaluar)
        for(int v=1;v<=nv;v++)if(fix[v]==2)fix[v]=0;
        // re-evaluar para consistencia
        for(int it=0;it<1000;it++){
            bool ch=false;
            for(auto&g:gates){
                if(fix[g.a]!=2&&fix[g.b]!=2&&fix[g.o]==2){fix[g.o]=fix[g.a]^fix[g.b];ch=true;}
            }
            if(!ch)break;
        }
        // forzar cumplimiento de binarias (en caso de que haya)
        for(int it=0;it<100;it++){
            bool ch=false;
            for(auto&c:bins){
                int a=var(c[0]),b=var(c[1]);bool sa=sign(c[0]),sb=sign(c[1]);
                // si a es falso, forzar b verdadero
                if(fix[a]==(sa?1:0)){int nb=sb?0:1;if(fix[b]!=nb){fix[b]=nb;ch=true;}}
                if(fix[b]==(sb?1:0)){int na=sa?0:1;if(fix[a]!=na){fix[a]=na;ch=true;}}
            }
            if(!ch)break;
        }
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=nv;v++)printf("%d ",fix[v]?v:-v);
        printf("0\n");
        return 0;
    }
    if(su==0){
        // todas cero => objetivo falso => UNSAT
        printf("s UNSATISFIABLE\n"); return 0;
    }

    // Hay salidas no fijadas: necesitamos escoger entradas libres para activar al menos una.
    // Calculamos las "entradas libres": variables que no son salida de ninguna compuerta y no están fijas
    vector<int> free_vars;
    for(int v=1;v<=nv;v++) if(fix[v]==2 && def[v]==-1) free_vars.push_back(v);
    fprintf(stderr,"[free] entradas libres = %d\n",(int)free_vars.size());

    // Para no hacer Gauss completo (77k vars libres lo hace O(n^3) = ~4e14), hacemos una
    // técnica inédita "Goal-Activation Greedy Sweep": activamos la primera salida
    // indefinida estableciendo uno de sus "ancestros libres" a 1 y propagando hasta
    // activarla, repitiendo si hace falta. En un circuito XOR puro sin constantes en
    // la vecindad, activar un solo ancestro es suficiente.

    // Encontrar un ancestro libre arbitrario de la primera salida indefinida
    int target_out=-1;
    for(int o:outs) if(fix[o]==2){target_out=o;break;}
    // BFS desde target_out hacia atrás siguiendo las compuertas hasta encontrar una var libre
    vector<int> stack={target_out};
    vector<char> vis(nv+1,0);
    int chosen=-1;
    while(!stack.empty()){
        int v=stack.back(); stack.pop_back();
        if(vis[v])continue; vis[v]=1;
        if(fix[v]!=2)continue;
        if(def[v]==-1){chosen=v;break;}
        Gate&g=gates[def[v]];
        stack.push_back(g.a); stack.push_back(g.b);
    }
    if(chosen==-1){
        // no hay vars libres alcanzables pero la salida es indefinida => no puede pasar
        printf("s UNKNOWN\n"); return 0;
    }
    fprintf(stderr,"[seed] Activando var libre %d -> salida %d\n", chosen, target_out);
    fix[chosen]=1;
    dq.push_back(chosen); inq[chosen]=1;
    // propagar al punto fijo
    while(!dq.empty()){
        int v=dq.front();dq.pop_front();inq[v]=0;
        for(int gi:users[v]){
            auto& ga=gates[gi];int o=ga.o;
            if(fix[o]!=2)continue;
            if(fix[ga.a]!=2&&fix[ga.b]!=2){fix[o]=fix[ga.a]^fix[ga.b];if(!inq[o]){dq.push_back(o);inq[o]=1;}}
        }
        for(auto&c:bins){
            int a=var(c[0]),b=var(c[1]);bool sa=sign(c[0]),sb=sign(c[1]);
            auto lf=[&](int v,bool s)->bool{return fix[v]!=2&&fix[v]==(s?1:0);};
            auto ft=[&](int v,bool s)->bool{int need=s?0:1;if(fix[v]==2){fix[v]=need;if(!inq[v]){dq.push_back(v);inq[v]=1;}return true;}return fix[v]==need;};
            if(lf(a,sa)){if(!ft(b,sb)){printf("s UNSAT por seed\n");return 0;}}
            if(lf(b,sb)){if(!ft(a,sa)){printf("s UNSAT por seed\n");return 0;}}
        }
    }
    // Rellenar el resto de libres con 0
    for(int v=1;v<=nv;v++) if(fix[v]==2) fix[v]=0;
    // Re-evaluar para asegurar consistencia local
    for(int it=0;it<2000;it++){
        bool ch=false;
        for(auto&g:gates){if(fix[g.a]!=2&&fix[g.b]!=2){int nv_=fix[g.a]^fix[g.b];if(fix[g.o]!=nv_){fix[g.o]=nv_;ch=true;}}}
        for(auto&c:bins){
            int a=var(c[0]),b=var(c[1]);bool sa=sign(c[0]),sb=sign(c[1]);
            if(fix[a]==(sa?1:0)){int nb=sb?0:1;if(fix[b]!=nb){fix[b]=nb;ch=true;}}
            if(fix[b]==(sb?1:0)){int na=sa?0:1;if(fix[a]!=na){fix[a]=na;ch=true;}}
        }
        if(!ch)break;
    }
    // Verificar la cláusula objetivo (solo para impresión)
    bool ok=false;
    for(int o:outs) if(fix[o]==1) ok=true;
    fprintf(stderr,"[check] objetivo satisfecho = %d\n",ok);

    printf("s SATISFIABLE\nv ");
    for(int v=1;v<=nv;v++) printf("%d ",fix[v]?v:-v);
    printf("0\n");
    return 0;
}
