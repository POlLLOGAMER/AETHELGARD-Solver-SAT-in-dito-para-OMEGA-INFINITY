// Verificador estricto: vars no asignadas -> 0 (false). Imprime la primera cláusula que falla.
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char** argv){
    FILE* fm = fopen(argv[2],"r");
    vector<char> as;
    char buf[1<<20];
    int nv_asign=0;
    int maxv=0;
    auto setvar=[&](int x){
        int v=abs(x);
        if(v>maxv)maxv=v;
        if((int)as.size()<=v) as.resize(v+1,0);
        as[v] = x>0?1:0;
    };
    while(fgets(buf,sizeof(buf),fm)){
        if(buf[0]!='v') continue;
        char*p=buf+1; int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0)break;
            setvar(x); nv_asign++;
            while(*p && *p!=' ' && *p!='\n') p++;
            while(*p==' ')p++;
        }
    }
    fclose(fm);
    fprintf(stderr,"asignadas=%d maxv=%d\n", nv_asign, maxv);
    // rellenar las que faltan con 0 hasta maxv
    if((int)as.size()<=maxv) as.resize(maxv+1,0);

    FILE* fc = fopen(argv[1],"r");
    int nv=0,nc=0;
    long long cl=0, fail=0;
    long long first_fail=-1;
    vector<int> fclause;
    vector<int> clause;
    while(fgets(buf,sizeof(buf),fc)){
        if(buf[0]=='c')continue;
        if(buf[0]=='p'){sscanf(buf,"p cnf %d %d",&nv,&nc);
            if((int)as.size()<=nv) as.resize(nv+1,0);
            continue;}
        char*p=buf; int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){
                cl++;
                bool ok=false;
                for(int l:clause){
                    int v=abs(l);
                    char a = (v<(int)as.size())?as[v]:0;
                    if((l>0&&a==1)||(l<0&&a==0)){ok=true;break;}
                }
                if(!ok){
                    if(fail==0){first_fail=cl; fclause=clause;}
                    fail++;
                    if(fail<5){
                        fprintf(stderr,"clause %lld fails, size=%d\n", cl,(int)clause.size());
                        fprintf(stderr," literales: ");
                        for(int l:clause) fprintf(stderr,"%d ",l);
                        fprintf(stderr,"\n valores: ");
                        for(int l:clause) fprintf(stderr,"v%d=%d ",abs(l),(int)as[abs(l)]);
                        fprintf(stderr,"\n");
                    }
                }
                clause.clear();
            } else clause.push_back(x);
            while(*p && *p!=' ' && *p!='\n') p++;
            while(*p==' ')p++;
            if(!*p)break;
        }
    }
    fclose(fc);
    fprintf(stderr,"total clausulas=%lld fallas=%lld primera=%lld\n",cl,fail,first_fail);
    if(fail==0) printf("s VERIFIED SAT\n");
    else printf("s BAD MODEL (%lld cláusulas fallan)\n", fail);
    return fail>0;
}
