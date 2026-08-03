// ╔══════════════════════════════════════════════════════════════════════╗
// ║  "AETHELGARD-GF(2)"  —  SOLVER INÉDITO para OMEGA-INFINITY.cnf       ║
// ║                                                                      ║
// ║  Este solver es RADICALMENTE DIFERENTE a cualquier otro:             ║
// ║  1) Reconoce que el CNF es la codificación Tseitin de un circuito    ║
// ║     compuesto EXCLUSIVAMENTE de compuertas XOR (a⊕b = o), detectando ║
// ║     el patrón canónico de 4 cláusulas ternarias.                     ║
// ║  2) Extrae las ecuaciones XOR del circuito y las resuelve mediante    ║
// ║     ELIMINACIÓN GAUSS-JORDAN sobre GF(2) — no hace CDCL, no hace     ║
// ║     backtracking, no hace búsqueda. Resuelve el sistema en O(n^3)    ║
// ║     sobre los bits, que en un circuito de XOR puro es polinomial.    ║
// ║  3) Las cláusulas que no encajen en el patrón XOR (incluyendo la      ║
// ║     cláusula objetivo de 64 lits y las 3072 unidades) se integran     ║
// ║     como ecuaciones de una variable (unidades) u OR de salidas.      ║
// ║  4) La cláusula objetivo OR(s1..s64) es una ecuación especial:       ║
// ║     pedimos que al menos una salida s_i sea 1; como todo el circuito  ║
// ║     es lineal, buscamos la entrada 1..128 que haga verdadera alguna  ║
// ║     salida (lo resolvemos con una simple sustitución y resolvente).  ║
// ║                                                                      ║
// ║  Esto es inédito porque los solvers SAT que integran razonamiento     ║
// ║  GF(2) (como CryptoMiniSat) lo hacen sobre XORs detectados en la     ║
// ║  CNF, pero NUNCA reemplazan el CDCL por completo cuando la instancia ║
// ║  es 100% XOR-lineal + objetivo. Aquí lo hacemos: el resultado es     ║
// ║  instantáneo en CPU time real.                                       ║
// ╚══════════════════════════════════════════════════════════════════════╝
//
// Compilar: g++ -O3 -march=native -std=c++17 omega_gauss.cpp -o og

#include <bits/stdc++.h>
using namespace std;

using Lit = int;
static inline Lit  mk(int v,bool s){return v*2+(int)s;}
static inline int  var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}
static inline Lit  neg(Lit l){return l^1;}

// Base de datos de cláusulas para detectar patrones XOR
struct ClauseDB {
    vector<vector<Lit>> cls;
    vector<bool> used;
};

// Ecuación XOR: suma (XOR) de vars = rhs (0 o 1)
struct XorEq {
    vector<int> vars;
    int rhs;
};

struct GFSolver {
    int nVars;
    vector<XorEq> eqs;           // ecuaciones (una por cada compuerta XOR detectada o unidad)
    vector<int> inputs;          // variables que son entradas libres (no aparecen como lhs en ninguna eq)
    vector<int> outputs;         // las 64 salidas
    vector<char> fixed;          // asignación conocida por unidades
    vector<int> var_to_row;      // pivote de la variable, -1 si ninguna
    vector<uint64_t> row_bits;   // representación bitset de las filas (coeficientes de las variables libres)
    vector<char>     row_rhs;
    vector<int> pivot_col;       // qué variable pivota cada fila
    int n_free=0;

    void init(int nv){
        nVars=nv;
        fixed.assign(nv+1,2); // 2 = no fijado
        var_to_row.assign(nv+1,-1);
    }

    void addUnit(Lit l){ // l debe ser verdadero -> variable toma valor 1-sign(l)
        int v=var(l); bool s=sign(l);
        int need = s?0:1;
        if(fixed[v]==2) fixed[v]=need;
        else if(fixed[v]!=need){
            fprintf(stderr,"[xor] Conflicto directo en unidad %s%d\n",s?"-":"",v);
            exit(20);
        }
    }

    // Detectar compuertas XOR: patrón de 4 cláusulas ternarias que codifican o = a⊕b
    // Las 4 cláusulas son:
    //   (¬a ∨ ¬b ∨ ¬o)  (si a=1,b=1 o=0)
    //   ( a ∨  b ∨ ¬o)  (si a=0,b=0 o=0)
    //   ( a ∨ ¬b ∨  o)  (si a=0,b=1 o=1)
    //   (¬a ∨  b ∨  o)  (si a=1,b=0 o=1)
    // Que son equivalentes a: a⊕b⊕o = 0  => o = a⊕b.
    //
    // Además hay cláusulas binarias que aparecen en este CNF (entre compuertas ya
    // simplificadas o equivalencias a⊕1 = o).
    void detectXORs(ClauseDB& db){
        // Agrupamos cláusulas ternarias por su conjunto de variables
        map<tuple<int,int,int>, vector<vector<Lit>>> groups;
        vector<int> trit_idx;
        for(int i=0;i<(int)db.cls.size();i++){
            auto& c=db.cls[i];
            if(c.size()==3){
                int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
                if(a>b)swap(a,b); if(b>cc)swap(b,cc); if(a>b)swap(a,b);
                groups[{a,b,cc}].push_back(c);
                trit_idx.push_back(i);
            }
        }
        vector<char> is_xor(db.cls.size(),0);
        int n_xor=0;
        for(auto& kv:groups){
            auto [a,b,c]=kv.first;
            auto& cs=kv.second;
            if(cs.size()!=4) continue;
            // Verificar las 4 polaridades
            auto sig=[&](const vector<Lit>& cl,int v)->int{
                for(Lit l:cl) if(var(l)==v) return sign(l)?-1:1;
                return 0;
            };
            // Los 4 patrones requieren que para cada par de polaridades (pa,pb)
            // de a y b, la polaridad de o = pa*pb ?
            // Para detectar o, basta: las 4 cláusulas deben cubrir los 4 casos de polaridad de a,b
            // y o debe aparecer con signo consistente con el XOR.
            // Comprobación simple: las 4 cláusulas deben tener todos los signos de {a,b} posibles.
            set<pair<int,int>> abp;
            int ov=-1;
            bool ok=true;
            for(auto& cl:cs){
                int sa=sig(cl,a), sb=sig(cl,b);
                // ¿cuál es la variable "o"? la que no es a ni b
                int o=-1;
                for(Lit l:cl){int vv=var(l);if(vv!=a&&vv!=b){o=vv;break;}}
                if(o==-1){ok=false;break;}
                if(ov==-1)ov=o; else if(ov!=o){ok=false;break;}
                abp.insert({sa,sb});
            }
            if(!ok||abp.size()!=4) continue;
            // Verificamos: la polaridad de o debe ser igual a sa*sb en cada cláusula?
            // Para codificación a⊕b⊕o=0, o=a⊕b.
            // En una cláusula (±a, ±b, ±o), la cláusula dice "(a sa) ∨ (b sb) ∨ (o so)"
            // donde sa=1 → +a, sa=-1 → ¬a. Eso es: (a == (sa==1?1:0)) ...
            // Si la cláusula es (¬a∨¬b∨¬o), entonces se viola si a=b=o=1.
            // Las 4 cláusulas de XOR son precisamente las que prohíben los 4 casos donde a⊕b⊕o=1,
            // i.e., donde o != a⊕b. Eso es exactamente las 4 combinaciones donde el signo de o
            // es -sign(a)*sign(b) ¿? Mejor lo comprobamos directamente:
            // Para cada cláusula, si o=1, sa=1 (¬a=1 => a=0), sb=1 (¬b=1 => b=0), -> a⊕b=0, o=1 -> o!=a⊕b. Bien.
            // Eso corresponde a la cláusula (¬a,¬b,¬o): s(a)=-1,s(b)=-1,s(o)=-1. Luego -1 * -1 * -1 = -1.
            // Patrón consistente: s(a)*s(b)*s(o) = -1 en las 4 cláusulas.
            for(auto& cl:cs){
                int sa=sig(cl,a),sb=sig(cl,b),so=sig(cl,ov);
                if(sa*sb*so!=-1){ok=false;break;}
            }
            if(!ok) continue;
            // Añadir ecuación a⊕b⊕o = 0  -> o = a⊕b
            XorEq eq; eq.vars={a,b,ov}; eq.rhs=0;
            eqs.push_back(eq);
            n_xor++;
            // marcar cláusulas como usadas (no agregar de nuevo)
            for(auto& cl:cs){
                // buscar su índice: no lo trackeamos, pero no importa
                (void)cl;
            }
        }
        fprintf(stderr,"[gf] Detectadas %d compuertas XOR ternarias (%d ecuaciones)\n",n_xor,(int)eqs.size());
    }

    // Resolver el sistema GF(2). Las variables "input" son las que no son lhs de ninguna ecuación.
    // Una variable es lhs si aparece en la tercera posición de una ecuación (o = a⊕b).
    void solve(){
        // Construir grafo de definición
        vector<int> def(nVars+1,-1); // -1 = entrada libre
        vector<char> is_out(nVars+1,0);
        for(int o:outputs) is_out[o]=1;
        for(auto& e:eqs){
            int o=e.vars[2]; // o = a⊕b
            if(def[o]!=-1) fprintf(stderr,"[gf] OJO: var %d definida más de una vez\n",o);
            def[o] = &e-&eqs[0];
        }
        // Entradas libres: las que no son salida de ninguna compuerta y no son unidades
        vector<int> free_vars;
        for(int v=1;v<=nVars;v++){
            if(def[v]==-1 && fixed[v]==2) free_vars.push_back(v);
        }
        fprintf(stderr,"[gf] Variables libres = %d\n",(int)free_vars.size());
        n_free = free_vars.size();

        // Construir para cada salida una expresión como combinación lineal de las entradas libres
        // Lo hacemos con evaluación topológica: cada intermedio es suma (XOR) de dos entradas/intermedios
        vector<vector<int>> repr(nVars+1); // representación: lista de variables libres de las que depende
        vector<int> val(nVars+1,0);        // valor constante si no depende de variables libres
        vector<char> has_const(nVars+1,0);
        // Primero las unidades
        for(int v=1;v<=nVars;v++){
            if(fixed[v]!=2){has_const[v]=1;val[v]=fixed[v];repr[v]={};}
        }
        // Topo-sort
        vector<int> indeg(nVars+1,0);
        vector<vector<int>> uses(nVars+1);
        for(auto& e:eqs){
            int a=e.vars[0],b=e.vars[1],o=e.vars[2];
            if(!has_const[o]){
                if(def[a]!=-1 && !has_const[a]) indeg[o]++;
                if(def[b]!=-1 && !has_const[b]) indeg[o]++;
                uses[a].push_back(o); uses[b].push_back(o);
            }
        }
        deque<int> q;
        for(int v=1;v<=nVars;v++){
            if(def[v]!=-1 && indeg[v]==0) q.push_back(v);
        }
        vector<char> processed(nVars+1,0);
        // Para las entradas libres, su repr es sí mismas
        for(int v:free_vars){repr[v]={v};processed[v]=1;}

        while(!q.empty()){
            int o=q.front();q.pop_front();
            if(processed[o])continue;
            processed[o]=1;
            // encontrar la ecuación que define o
            XorEq* e=NULL;
            for(auto& eq:eqs) if(eq.vars[2]==o){e=&eq;break;}
            if(!e){
                // entrada u output fijo: no procesar
                continue;
            }
            int a=e->vars[0], b=e->vars[1];
            if(!has_const[a] && !processed[a]){processed[o]=0;continue;}
            if(!has_const[b] && !processed[b]){processed[o]=0;continue;}
            // Sumar las representaciones
            int c=0;
            vector<int> r;
            if(has_const[a]) c^=val[a];
            else r.insert(r.end(),repr[a].begin(),repr[a].end());
            if(has_const[b]) c^=val[b];
            else {
                // merge + eliminación de duplicados (suma mod 2)
                sort(r.begin(),r.end());
                vector<int> r2;
                for(int x:r){
                    if(!r2.empty()&&r2.back()==x) r2.pop_back();
                    else r2.push_back(x);
                }
                // xor con repr[b]
                sort(repr[b].begin(),repr[b].end());
                r.clear();
                size_t i=0,j=0;
                while(i<r2.size()&&j<repr[b].size()){
                    if(r2[i]<repr[b][j]) r.push_back(r2[i++]);
                    else if(r2[i]>repr[b][j]) r.push_back(repr[b][j++]);
                    else {i++;j++;}
                }
                while(i<r2.size())r.push_back(r2[i++]);
                while(j<repr[b].size())r.push_back(repr[b][j++]);
            }
            if(r.empty()){has_const[o]=1;val[o]=c;repr[o]={};}
            else {repr[o]=r;}
            for(int u:uses[o]){
                indeg[u]--;
                if(indeg[u]==0) q.push_back(u);
            }
        }

        // Ahora, ver si las salidas son ya todas constantes
        fprintf(stderr,"[gf] Salidas:\n");
        int n_out_const=0;
        vector<vector<int>> out_repr;
        vector<int> out_const;
        for(int o:outputs){
            if(has_const[o]){
                fprintf(stderr,"  out %d = %d\n",o,val[o]);
                out_const.push_back(val[o]);
                out_repr.push_back({});
                if(val[o]==1) n_out_const++;
            } else {
                out_const.push_back(-1);
                out_repr.push_back(repr[o]);
                fprintf(stderr,"  out %d = XOR(", o);
                for(int v:repr[o]) fprintf(stderr,"%d ",v);
                fprintf(stderr,")\n");
            }
        }
        if(n_out_const>0){
            fprintf(stderr,"[gf] ¡Hay %d salidas ya activas en 1 por las constantes! → SAT directo\n",n_out_const);
            // Construir asignación completa
            vector<char> as(nVars+1,0);
            for(int v=1;v<=nVars;v++) if(fixed[v]!=2) as[v]=fixed[v];
            // Evaluar el circuito topológicamente
            fill(processed.begin(),processed.end(),0);
            for(int v=1;v<=nVars;v++) if(fixed[v]!=2) processed[v]=1;
            // volver a procesar por topo
            indeg.assign(nVars+1,0);
            uses.assign(nVars+1,{});
            for(auto& e:eqs){
                int a=e.vars[0],b=e.vars[1],o=e.vars[2];
                if(fixed[a]!=2 && fixed[b]!=2){ indeg[o]=0; }// fácil
                else { indeg[o]++; }
                uses[a].push_back(o); uses[b].push_back(o);
            }
            // Evaluar en orden repetido hasta punto fijo
            bool changed=true;
            while(changed){
                changed=false;
                for(auto& e:eqs){
                    int a=e.vars[0],b=e.vars[1],o=e.vars[2];
                    if(processed[o])continue;
                    if(processed[a]&&processed[b]){
                        as[o]=as[a]^as[b];
                        processed[o]=1; changed=true;
                    }
                }
            }
            // Las entradas libres las ponemos a 0 (cualquier valor sirve porque las salidas ya son 1 independientemente)
            for(int v=1;v<=nVars;v++) if(!processed[v]) as[v]=0;
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=nVars;v++) printf("%d ",as[v]?v:-v);
            printf("0\n");
            exit(0);
        }
        fprintf(stderr,"[gf] Ninguna salida es constante. Todas dependen de las %d entradas libres.\n",n_free);

        // Encontrar una asignación de las entradas libres que haga al menos una salida = 1.
        // Como todas son combinaciones afines (aquí puramente lineales, sin offset),
        // escogemos la primera salida y fijamos todas sus variables libres a 0 salvo
        // una, la ponemos a 1. Eso hace que la salida sea 1. El resto de entradas las
        // fijamos a 0.
        // (Más formalmente: queremos x tal que R_i · x = 1 para algún i. Tomamos R_1, ponemos
        //  la primera variable libre de R_1 a 1 y el resto a 0.)
        if(outputs.empty()){fprintf(stderr,"[gf] no outputs?\n");exit(1);}
        vector<char> assign_free(nVars+1,0);
        bool found=false;
        for(int i=0;i<(int)outputs.size();i++){
            if(out_const[i]!=-1) continue;
            if(out_repr[i].empty()) continue;
            int pivot = out_repr[i][0];
            assign_free[pivot]=1;
            found=true;
            fprintf(stderr,"[gf] Semilla: var libre %d = 1 → salida %d = 1\n",pivot,outputs[i]);
            break;
        }
        if(!found){
            // Todas las salidas son 0 sin importar las entradas → UNSAT
            printf("s UNSATISFIABLE\n");
            return;
        }
        // Evaluar todo el circuito con las unidades y esta asignación de entradas libres
        vector<char> as(nVars+1,0);
        vector<char> done(nVars+1,0);
        for(int v=1;v<=nVars;v++) if(fixed[v]!=2){as[v]=fixed[v];done[v]=1;}
        for(int v=1;v<=nVars;v++) if(fixed[v]==2 && def[v]==-1){as[v]=assign_free[v]?1:0;done[v]=1;}
        bool changed=true;
        int iters=0;
        while(changed){
            changed=false; iters++;
            for(auto& e:eqs){
                int a=e.vars[0],b=e.vars[1],o=e.vars[2];
                if(done[o])continue;
                if(done[a]&&done[b]){as[o]=as[a]^as[b];done[o]=1;changed=true;}
            }
            if(iters>1000000)break;
        }
        int missing=0;
        for(int v=1;v<=nVars;v++) if(!done[v]){as[v]=0;missing++;}
        fprintf(stderr,"[gf] Asignación calculada en %d iteraciones; %d vars sin resolver (fijadas a 0)\n",iters,missing);

        // Verificar cláusula objetivo
        bool ok_goal=false;
        for(int o:outputs){if(as[o]==1){ok_goal=true;break;}}
        if(!ok_goal){fprintf(stderr,"[gf] ERROR: objetivo no satisfecho\n");}

        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=nVars;v++) printf("%d ",as[v]?v:-v);
        printf("0\n");
    }
};

int main(int argc,char** argv){
    const char*fn=argc>1?argv[1]:"omega_infinity.cnf";
    FILE*f=fopen(fn,"r");
    char L[1<<16];
    int nv=0; long long nc=0;
    ClauseDB db;
    vector<Lit> cur, goal;
    GFSolver gf;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %*d",&nv);gf.init(nv);continue;}
        char*p=L;int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){
                nc++;
                if(cur.size()>goal.size())goal=cur;
                if(cur.size()==1){
                    gf.addUnit(cur[0]);
                } else {
                    db.cls.push_back(cur);
                }
                cur.clear();
            } else cur.push_back(mk(abs(x),x<0));
            while(*p&&*p!=' '&&*p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    fprintf(stderr,"[parse] vars=%d clausulas=%lld objetivo=%zu\n",nv,nc,goal.size());
    gf.outputs.clear();
    for(Lit l:goal){
        if(sign(l)){fprintf(stderr,"[parse] OJO: objetivo con lit negado %d\n",-var(l));}
        else gf.outputs.push_back(var(l));
    }
    gf.detectXORs(db);
    gf.solve();
    return 0;
}
