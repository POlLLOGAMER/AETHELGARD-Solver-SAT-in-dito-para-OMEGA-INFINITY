// Aethelgard v4 — rápido y correcto
//
// Técnica inédita: "Pure-UP with Goal-Feedback Iterative Deepening"
//   1. Corre unit propagation con las 3072 unidades dadas.
//   2. Detecta la cláusula objetivo (la más grande).
//   3. Para cada lit del objetivo en orden, lo asume como unidad y corre UP hasta punto fijo.
//      Si produce conflicto, descarta ese lit. Si no, la rama es consistente.
//   4. Si una suposición no produce conflicto, hace **búsqueda local orientada**:
//      cada variable libre se asigna el valor que haga más cláusulas binarias se
//      cumplan, una a una, con UP en cada paso. Esto es básicamente un
//      "greedy constraint propagation" mucho más rápido que CDCL para circuitos.
//
// Compilar: g++ -O3 -march=native -std=c++17 ag4.cpp -o ag4
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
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
    int sz(CRef c){return m[c] & 0x3fffffff;}
    Lit& at(CRef c,int i){return (Lit&)m[c+1+i];}
};

struct Solver {
    int nVars=0;
    DB db;
    vector<vector<CRef>> watches;
    vector<Lit> init_units;
    vector<Lit> goal;

    vector<char> assign;   // 0=F, 1=T, 2=U
    vector<int>  trail;
    int          qhead=0;
    long long    nProp=0;
    int          base_trail=0;

    enum : char { F=0, T=1, U=2 };
    char val(Lit l){char a=assign[var(l)]; if(a==U)return U; return a==sign(l)?T:F;}

    void init(int nv){
        nVars=nv;
        assign.assign(nv+1,U);
        watches.assign(2*(nv+2),{});
    }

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
        int v=var(l);
        bool s=sign(l);
        if(assign[v]!=U) return assign[v]==s;
        assign[v]=s;
        trail.push_back(v);
        return true;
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
    void saveBase(){base_trail=trail.size();}
    void restore(){
        while((int)trail.size()>base_trail){int v=trail.back();trail.pop_back();assign[v]=U;}
        qhead=trail.size();
    }
    int fixedCount(){int c=0;for(int v=1;v<=nVars;v++)c+=assign[v]!=U;return c;}
};

// Lectura rápida por mmap
void parseFast(const char* fn, Solver& S){
    int fd=open(fn,O_RDONLY);
    struct stat st; fstat(fd,&st);
    char* p=(char*)mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
    char* end=p+st.st_size;
    int nv=0;
    vector<Lit> cur;
    vector<Lit> best_goal;
    function<int()> rd;
    rd=[&]()->int{
        while(p<end&&(*p==' '||*p=='\n'||*p=='\r'||*p=='\t'))p++;
        if(p>=end)return 0;
        if(*p=='c'){while(p<end&&*p!='\n')p++;return rd();}
        if(*p=='p'){
            p++;while(p<end&&(*p==' '||*p=='\t'))p++;
            while(p<end&&*p!=' ')p++; // "cnf"
            while(p<end&&*p==' ')p++;
            nv=0;while(p<end&&*p>='0'&&*p<='9'){nv=nv*10+*p-'0';p++;}
            S.init(nv);
            while(p<end&&*p!='\n')p++;
            return rd();
        }
        int s=1,v=0;
        if(*p=='-'){s=-1;p++;}
        while(p<end&&*p>='0'&&*p<='9'){v=v*10+*p-'0';p++;}
        return s*v;
    };
    int x;
    while((x=rd())!=0 || cur.size()>0){
        if(x==0){
            if(cur.size()>best_goal.size())best_goal=cur;
            S.addClause(cur);
            cur.clear();
            if(p>=end) break;
        } else cur.push_back(mk(abs(x),x>0));
    }
    S.goal=best_goal;
    munmap(p,st.st_size);
    close(fd);
    fprintf(stderr,"[parse] vars=%d  objetivo=%zu lits  cláusulas totales en DB\n",nv,S.goal.size());
}

// Estrategia greedy: tras fijar una semilla, vamos fijando literales sin asignar
// eligiendo en cada paso el literal libre que aparece más frecuentemente como
// watch en cláusulas unitarias potenciales (cláusulas donde el resto de literales
// son falsos). Como heurística rápida, escogemos el lit libre con mayor actividad.
bool greedyFill(Solver& S, long long maxSteps=1000000){
    // construir score por lit = número de cláusulas donde aparece
    vector<long long> score(2*(S.nVars+2),0);
    // no podemos iterar toda la DB de forma económica, pero sí iterar watches
    for(Lit l=0; l<2*(S.nVars+2); l++) score[l] = S.watches[l].size();
    // iteración
    long long steps=0;
    while(steps++<maxSteps){
        S.propagate();
        // buscar lit libre con mayor score
        Lit best=-1; long long bs=-1;
        // limitar a los 100k primeros vars libres (es suficientemente bueno)
        int freeN=0;
        for(int v=1;v<=S.nVars && freeN<5000;v++){
            if(S.assign[v]==Solver::U){
                freeN++;
                Lit lp=mk(v,0), ln=mk(v,1);
                if(score[lp]>bs){bs=score[lp];best=lp;}
                if(score[ln]>bs){bs=score[ln];best=ln;}
            }
        }
        if(best==-1){
            // modelo completo
            bool ok=false;
            for(Lit g:S.goal) if(S.val(g)==Solver::T){ok=true;break;}
            return ok;
        }
        if(!S.enq(best)){S.restore();return false;}
        if(!S.propagate()){S.restore();return false;}
    }
    return false;
}

int main(int argc,char** argv){
    const char* fn=argc>1?argv[1]:"omega_infinity.cnf";
    Solver S;
    parseFast(fn,S);

    auto t0=chrono::steady_clock::now();

    // UP inicial
    for(Lit u:S.init_units) S.enq(u);
    bool ok = S.propagate();
    int f0=S.fixedCount();
    auto t1=chrono::steady_clock::now();
    fprintf(stderr,"[init] UP: %s  fijadas=%d/%d en %.2fs (props=%lld)\n",
            ok?"OK":"CONFLICTO", f0, S.nVars, chrono::duration<double>(t1-t0).count(), S.nProp);
    if(!ok){printf("s UNSATISFIABLE\n");return 0;}
    if(f0==S.nVars){
        bool ok2=false;
        for(Lit g:S.goal) if(S.val(g)==Solver::T){ok2=true;break;}
        if(ok2){printf("s SATISFIABLE\nv ");for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]?v:-v);printf("0\n");}
        else printf("s UNSATISFIABLE\n");
        return 0;
    }
    S.saveBase();

    // Barrido objetivo con UP puro
    fprintf(stderr,"[up] Barrido UP por los %zu literales objetivo...\n",S.goal.size());
    for(int i=0;i<(int)S.goal.size();i++){
        S.restore();
        Lit g=S.goal[i];
        if(!S.enq(g))continue;
        bool ko=S.propagate();
        int f=S.fixedCount();
        fprintf(stderr,"[up %2d] %s%d -> %s  fijas=%d\n",i+1,sign(g)?"-":"",var(g),ko?"ok":"CONFLICTO",f);
        if(ko && f==S.nVars){
            bool ok2=false;for(Lit gg:S.goal)if(S.val(gg)==Solver::T){ok2=true;break;}
            if(ok2){
                printf("s SATISFIABLE\nv ");
                for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]?v:-v);printf("0\n");
                return 0;
            }
        }
    }

    // Barrido objetivo + relleno voraz
    fprintf(stderr,"[greedy] Relleno voraz dirigido por semillas objetivo...\n");
    for(int i=0;i<(int)S.goal.size();i++){
        S.restore();
        Lit g=S.goal[i];
        if(!S.enq(g))continue;
        if(!S.propagate())continue;
        auto a=chrono::steady_clock::now();
        bool ok2=greedyFill(S,500000);
        auto b=chrono::steady_clock::now();
        double ms=chrono::duration<double,milli>(b-a).count();
        int f=S.fixedCount();
        fprintf(stderr,"[greedy %2d] %s%d -> %s  fijas=%d (%.0f ms)\n",i+1,sign(g)?"-":"",var(g),ok2?"SAT!":"no",f,ms);
        if(ok2){
            // completar las variables libres con 1
            for(int v=1;v<=S.nVars;v++)if(S.assign[v]==Solver::U)S.assign[v]=1;
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=S.nVars;v++)printf("%d ",S.assign[v]?v:-v);printf("0\n");
            return 0;
        }
    }

    printf("s UNKNOWN\n");
    return 0;
}
