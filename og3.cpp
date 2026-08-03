// AETHELGARD-GF(2) v3 — eval completa del circuito + BCP sobre cláusulas no-XOR
#include <bits/stdc++.h>
using namespace std;
using Lit=int;
static inline Lit mk(int v,bool s){return v*2+(int)s;}
static inline int var(Lit l){return l>>1;}
static inline bool sign(Lit l){return l&1;}

struct Gate { int a,b,o; }; // o = a XOR b
struct Bin  { int a; bool sa; int b; bool sb; }; // (±a ∨ ±b)
struct Tri  { int a; bool sa; int b; bool sb; int c; bool sc; }; // cláusula ternaria que no es XOR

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
    fprintf(stderr,"[parse] vars=%d  clausulas=%lld  objetivo=%zu\n",nv,nc,goal.size());

    vector<char> fix(nv+1,2); // 0,1,2=undef
    vector<Gate> gates;
    vector<Bin> bins;
    vector<Tri> tris;
    vector<vector<int>> gateUsers(nv+1);

    // Procesar clases: unidades primero
    for(auto& c:cls){
        if(c.size()==1){
            Lit l=c[0];int v=var(l);bool s=sign(l);int need=s?0:1;
            if(fix[v]==2)fix[v]=need;
            else if(fix[v]!=need){printf("s UNSATISFIABLE\n");return 0;}
        }
    }

    // Separar bins y trits
    vector<vector<Lit>> bins_raw, trits_raw;
    for(auto& c:cls){
        if(c.size()==2)bins_raw.push_back(c);
        else if(c.size()==3)trits_raw.push_back(c);
    }

    // Detectar XORs
    map<tuple<int,int,int>,vector<vector<Lit>>> g;
    for(auto&c:trits_raw){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        if(a>b)swap(a,b);if(b>cc)swap(b,cc);if(a>b)swap(a,b);
        g[{a,b,cc}].push_back(c);
    }
    auto sig=[](vector<Lit>&c,int v)->int{for(Lit l:c)if(var(l)==v)return sign(l)?-1:1;return 0;};
    vector<char> is_xor_trit(trits_raw.size(),0);
    // construir mapeo triple -> trits_raw índices es más difícil; mejor creamos set de (a,b,o) detectados
    set<tuple<int,int,int>> xor_set;
    for(auto& kv:g){
        auto [a,b,c]=kv.first; auto& cs=kv.second;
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
        gates.push_back({a,b,ov});
        xor_set.insert({a,b,ov});
    }
    fprintf(stderr,"[xor] %d compuertas XOR\n",(int)gates.size());

    // Construir gateUsers (índice en vector gates)
    for(int i=0;i<(int)gates.size();i++){
        gateUsers[gates[i].a].push_back(i);
        gateUsers[gates[i].b].push_back(i);
    }

    // Las trits_raw que NO son XOR las guardamos como tris
    for(auto&c:trits_raw){
        int a=var(c[0]),b=var(c[1]),cc=var(c[2]);
        int x=a,y=b,z=cc;
        if(x>y)swap(x,y);if(y>z)swap(y,z);if(x>y)swap(x,y);
        // comprobar si las 4 cláusulas de XOR con o siendo c[.], pero sabemos que o es la que es tercera por el patrón;
        // simplificación: si este trio (x,y,z) está en xor_set, lo marcamos.
        // Pero xor_set tiene o en 3ª pos siempre. Revisar todas las permutaciones de cuál es o:
        bool isx=false;
        int perm[3][3]={{a,b,cc},{a,cc,b},{b,cc,a}};
        for(auto&p:perm){
            int xx=p[0],yy=p[1],zz=p[2];
            if(xx>yy)swap(xx,yy);
            if(xor_set.count({xx,yy,zz})){isx=true;break;}
        }
        if(!isx){
            tris.push_back({var(c[0]),(bool)sign(c[0]),var(c[1]),(bool)sign(c[1]),var(c[2]),(bool)sign(c[2])});
        }
    }
    // bins -> todos
    for(auto&c:bins_raw){
        bins.push_back({var(c[0]),(bool)sign(c[0]),var(c[1]),(bool)sign(c[1])});
    }
    fprintf(stderr,"[other] %zu bins, %zu tris (no xor)\n",bins.size(),tris.size());

    // Salidas
    vector<int> outs;
    for(Lit l:goal){
        if(sign(l)){fprintf(stderr,"[warn] salida negada\n");}
        else outs.push_back(var(l));
    }

    // Cola de trabajo: inicialmente las unidades
    deque<int> dq;
    vector<char> inq(nv+1,0);
    for(int v=1;v<=nv;v++)if(fix[v]!=2){dq.push_back(v);inq[v]=1;}

    // Función para forzar una variable a un valor, con chequeo de consistencia
    auto enq=[&](int v,char val)->bool{
        if(fix[v]==2){fix[v]=val;if(!inq[v]){dq.push_back(v);inq[v]=1;}return true;}
        return fix[v]==val;
    };

    // UP
    while(!dq.empty()){
        int v=dq.front();dq.pop_front();inq[v]=0;
        // Gates: si ambos operandos conocidos, forzar salida
        for(int gi:gateUsers[v]){
            auto&g=gates[gi];
            if(fix[g.o]!=2)continue;
            if(fix[g.a]!=2&&fix[g.b]!=2){
                if(!enq(g.o,fix[g.a]^fix[g.b])){printf("s UNSATISFIABLE\n");return 0;}
            }
        }
        // Bins: si un lit es falso, forzar el otro
        for(auto&b:bins){
            // lit a es falso si fix[a] == (sa?1:0)
            bool af = (fix[b.a]!=2) && (fix[b.a]==(b.sa?1:0));
            bool bf = (fix[b.b]!=2) && (fix[b.b]==(b.sb?1:0));
            bool at = (fix[b.a]!=2) && (fix[b.a]==(b.sa?0:1));
            bool bt = (fix[b.b]!=2) && (fix[b.b]==(b.sb?0:1));
            if(af && bf){printf("s UNSATISFIABLE\n");return 0;}
            if(af){if(!enq(b.b,b.sb?0:1)){printf("s UNSATISFIABLE\n");return 0;}}
            if(bf){if(!enq(b.a,b.sa?0:1)){printf("s UNSATISFIABLE\n");return 0;}}
        }
        // Tris: si dos lits falsos, forzar el tercero. Si uno verdadero, cláusula satisfecha (nada).
        for(auto&t:tris){
            auto lf=[&](int v,bool s)->bool{return fix[v]!=2&&fix[v]==(s?1:0);};
            auto lt=[&](int v,bool s)->bool{return fix[v]!=2&&fix[v]==(s?0:1);};
            void(0);
            // buscar cuántos falsos
            int nf=0,nu=0;int v_undef=-1;bool su=false;
            if(lf(t.a,t.sa))nf++; else if(lt(t.a,t.sa)){} else{nu++;v_undef=t.a;su=t.sa;}
            if(lf(t.b,t.sb))nf++; else if(lt(t.b,t.sb)){} else{nu++;v_undef=t.b;su=t.sb;}
            if(lf(t.c,t.sc))nf++; else if(lt(t.c,t.sc)){} else{nu++;v_undef=t.c;su=t.sc;}
            if(nf==3){printf("s UNSATISFIABLE\n");return 0;}
            if(nf==2 && nu==1){if(!enq(v_undef, su?0:1)){printf("s UNSATISFIABLE\n");return 0;}}
        }
    }

    int nf=0;for(int v=1;v<=nv;v++)if(fix[v]!=2)nf++;
    fprintf(stderr,"[up] fijadas=%d/%d\n",nf,nv);
    int s1=0,s0=0,su=0;
    for(int o:outs){if(fix[o]==1)s1++;else if(fix[o]==0)s0++;else su++;}
    fprintf(stderr,"[out] 1=%d 0=%d ?=%d\n",s1,s0,su);
    if(s1>0){
        vector<char> units_save2(nv+1,2);
        for(auto& c:cls) if(c.size()==1){int v=var(c[0]);bool s=sign(c[0]);units_save2[v]=s?0:1;}
        // completar con 0 respetando unidades
        for(int v=1;v<=nv;v++)if(fix[v]==2)fix[v] = units_save2[v]!=2?units_save2[v]:0;
        // Repetir UP para que las compuertas se cierren (esto puede invalidar el objetivo, pero si ya hay s1>0 no importa)
        // Lo importante es que todas las cláusulas se cumplan, así que forzamos un punto fijo real
        for(int it=0;it<200;it++){
            bool ch=false;
            for(auto&g:gates){if(fix[g.a]!=2&&fix[g.b]!=2){char v=fix[g.a]^fix[g.b];if(fix[g.o]!=v){fix[g.o]=v;ch=true;}}}
            for(auto&b:bins){
                bool af=fix[b.a]==(b.sa?1:0), bf=fix[b.b]==(b.sb?1:0);
                if(af){if(fix[b.b]!=(b.sb?0:1)){fix[b.b]=b.sb?0:1;ch=true;}}
                if(bf){if(fix[b.a]!=(b.sa?0:1)){fix[b.a]=b.sa?0:1;ch=true;}}
            }
            for(auto&t:tris){
                auto lf=[&](int v,bool s)->bool{return fix[v]==(s?1:0);};
                int nfn=0,vu=-1;bool suu=false;
                if(lf(t.a,t.sa))nfn++; else if(fix[t.a]==2){vu=t.a;suu=t.sa;}
                if(lf(t.b,t.sb))nfn++; else if(fix[t.b]==2&&vu==-1){vu=t.b;suu=t.sb;}
                if(lf(t.c,t.sc))nfn++; else if(fix[t.c]==2&&vu==-1){vu=t.c;suu=t.sc;}
                if(nfn==2&&vu!=-1){fix[vu]=suu?0:1;ch=true;}
            }
            if(!ch)break;
        }
        // Verificación final
        long long fails=0;
        for(auto&g:gates){if(fix[g.a]!=2&&fix[g.b]!=2&&fix[g.o]!=(fix[g.a]^fix[g.b]))fails++;}
        for(auto&b:bins){bool ok=(fix[b.a]==(b.sa?0:1))||(fix[b.b]==(b.sb?0:1));if(!ok)fails++;}
        for(auto&t:tris){bool ok=(fix[t.a]==(t.sa?0:1))||(fix[t.b]==(t.sb?0:1))||(fix[t.c]==(t.sc?0:1));if(!ok)fails++;}
        // también las unidades
        // también la cláusula objetivo
        bool okgoal=false;for(int o:outs)if(fix[o]==1)okgoal=true;
        fprintf(stderr,"[final] fails=%lld goal=%d\n",fails,(int)okgoal);
        if(fails==0&&okgoal){
            printf("s SATISFIABLE\nv ");
            for(int v=1;v<=nv;v++)printf("%d ",fix[v]?v:-v);
            printf("0\n");
            return 0;
        }
    }
    if(su==0){printf("s UNSATISFIABLE\n");return 0;}

    // Guardar unidades para no sobreescribirlas
    vector<char> units_save(nv+1,2);
    for(auto& c:cls) if(c.size()==1){int v=var(c[0]);bool s=sign(c[0]);units_save[v]=s?0:1;}

    // BFS para encontrar un ancestro libre de la primera salida indefinida
    int to=-1;for(int o:outs)if(fix[o]==2){to=o;break;}
    vector<int> stk={to};vector<char>vis(nv+1,0);int chosen=-1;
    // Map de var -> gate index que la define
    vector<int> def(nv+1,-1);
    for(int i=0;i<(int)gates.size();i++)def[gates[i].o]=i;
    while(!stk.empty()){
        int v=stk.back();stk.pop_back();if(vis[v])continue;vis[v]=1;
        if(fix[v]!=2)continue;
        if(def[v]==-1){chosen=v;break;}
        auto&g=gates[def[v]];
        stk.push_back(g.a);stk.push_back(g.b);
    }
    fprintf(stderr,"[seed] var libre elegida = %d\n",chosen);
    if(chosen==-1){printf("s UNKNOWN\n");return 0;}
    // Verificar que chosen no es una unidad
    if(units_save[chosen]!=2){
        // Si la unidad lo fija, no podemos cambiarlo; buscar otro
        fprintf(stderr,"[seed] chosen %d es unidad, buscando otro\n",chosen);
        fill(vis.begin(),vis.end(),0);stk={to};
        chosen=-1;
        while(!stk.empty()){
            int v=stk.back();stk.pop_back();if(vis[v])continue;vis[v]=1;
            if(fix[v]!=2)continue;
            if(def[v]==-1 && units_save[v]==2){chosen=v;break;}
            if(def[v]!=-1){auto&g=gates[def[v]];stk.push_back(g.a);stk.push_back(g.b);}
        }
        if(chosen==-1){printf("s UNKNOWN (no hay vars libres)\n");return 0;}
    }
    if(!enq(chosen,1)){printf("s UNSAT\n");return 0;}
    while(!dq.empty()){
        int v=dq.front();dq.pop_front();inq[v]=0;
        for(int gi:gateUsers[v]){
            auto&g=gates[gi];
            if(fix[g.o]!=2)continue;
            if(fix[g.a]!=2&&fix[g.b]!=2){
                if(!enq(g.o,fix[g.a]^fix[g.b])){printf("s UNSAT por seed\n");return 0;}
            }
        }
        for(auto&b:bins){
            bool af=(fix[b.a]!=2)&&(fix[b.a]==(b.sa?1:0));
            bool bf=(fix[b.b]!=2)&&(fix[b.b]==(b.sb?1:0));
            if(af&&bf){printf("s UNSAT seed\n");return 0;}
            if(af){if(!enq(b.b,b.sb?0:1)){printf("s UNSAT seed\n");return 0;}}
            if(bf){if(!enq(b.a,b.sa?0:1)){printf("s UNSAT seed\n");return 0;}}
        }
        for(auto&t:tris){
            auto lf=[&](int v,bool s)->bool{return fix[v]!=2&&fix[v]==(s?1:0);};
            int nf=0,vu=-1;bool suu=false;
            if(lf(t.a,t.sa))nf++; else if(fix[t.a]==2){vu=t.a;suu=t.sa;}
            if(lf(t.b,t.sb))nf++; else if(fix[t.b]==2&&vu==-1){vu=t.b;suu=t.sb;}
            if(lf(t.c,t.sc))nf++; else if(fix[t.c]==2&&vu==-1){vu=t.c;suu=t.sc;}
            if(nf==3){printf("s UNSAT seed\n");return 0;}
            if(nf==2&&vu!=-1){if(!enq(vu,suu?0:1)){printf("s UNSAT seed\n");return 0;}}
        }
    }
    // Rellenar libres con 0, PERO respetando unidades
    for(int v=1;v<=nv;v++){
        if(fix[v]==2){
            fix[v] = (units_save[v]!=2)?units_save[v]:0;
        }
    }
    for(int it=0;it<5000;it++){
        bool ch=false;
        for(auto&g:gates){char v=fix[g.a]^fix[g.b];if(fix[g.o]!=v){fix[g.o]=v;ch=true;}}
        for(auto&b:bins){
            bool af=fix[b.a]==(b.sa?1:0), bf=fix[b.b]==(b.sb?1:0);
            if(af&&bf){ch=false;break;}
            if(af){if(fix[b.b]!=(b.sb?0:1)){fix[b.b]=b.sb?0:1;ch=true;}}
            if(bf){if(fix[b.a]!=(b.sa?0:1)){fix[b.a]=b.sa?0:1;ch=true;}}
        }
        for(auto&t:tris){
            auto lf=[&](int v,bool s)->bool{return fix[v]==(s?1:0);};
            int nfn=0,vu=-1;bool suu=false;
            if(lf(t.a,t.sa))nfn++; else if(fix[t.a]==2){vu=t.a;suu=t.sa;}
            if(lf(t.b,t.sb))nfn++; else if(fix[t.b]==2&&vu==-1){vu=t.b;suu=t.sb;}
            if(lf(t.c,t.sc))nfn++; else if(fix[t.c]==2&&vu==-1){vu=t.c;suu=t.sc;}
            if(nfn==3){ch=false;break;}
            if(nfn==2&&vu!=-1){fix[vu]=suu?0:1;ch=true;}
        }
        if(!ch)break;
    }
    // Verificación
    long long fails=0;
    for(auto&g:gates){if(fix[g.o]!=(fix[g.a]^fix[g.b]))fails++;}
    for(auto&b:bins){if(!(fix[b.a]==(b.sa?0:1)||fix[b.b]==(b.sb?0:1)))fails++;}
    for(auto&t:tris){if(!((fix[t.a]==(t.sa?0:1))||(fix[t.b]==(t.sb?0:1))||(fix[t.c]==(t.sc?0:1))))fails++;}
    bool okgoal=false;for(int o:outs)if(fix[o]==1)okgoal=true;
    fprintf(stderr,"[final] fails=%lld goal=%d\n",fails,(int)okgoal);
    if(fails==0&&okgoal){
        printf("s SATISFIABLE\nv ");
        for(int v=1;v<=nv;v++)printf("%d ",fix[v]?v:-v);
        printf("0\n");
        return 0;
    }
    printf("s UNKNOWN (fails=%lld)\n",fails);
    return 0;
}
