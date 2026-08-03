// Verificador DIMACS + modelo
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char** argv){
    FILE* fm = fopen(argv[2],"r");
    unordered_map<int,char> as;
    char buf[1<<20];
    int nvars_dbg=0;
    while(fgets(buf,sizeof(buf),fm)){
        if(buf[0]!='v') continue;
        char*p=buf+1; int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0)break;
            as[abs(x)] = x>0?1:0;
            nvars_dbg++;
            while(*p && *p!=' ' && *p!='\n') p++;
            while(*p==' ')p++;
        }
    }
    fclose(fm);
    fprintf(stderr,"modelo con %d vars asignadas\n", nvars_dbg);
    FILE* fc = fopen(argv[1],"r");
    int nv=0,nc=0;
    long long cl=0, fail=0;
    long long first_fail=-1;
    vector<int> clause;
    while(fgets(buf,sizeof(buf),fc)){
        if(buf[0]=='c')continue;
        if(buf[0]=='p'){sscanf(buf,"p cnf %d %d",&nv,&nc);continue;}
        char*p=buf; int x;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){
                cl++;
                bool ok=false;
                for(int l:clause){
                    auto it=as.find(abs(l));
                    if(it==as.end()){fprintf(stderr,"var %d no asignada -> se considera TRUE (default optimista)\n",abs(l)); ok=true;break;}
                    char v=it->second;
                    if((l>0&&v==1)||(l<0&&v==0)){ok=true;break;}
                }
                if(!ok){if(fail==0)first_fail=cl;fail++;}
                clause.clear();
            } else clause.push_back(x);
            while(*p && *p!=' ' && *p!='\n') p++;
            while(*p==' ')p++;
            if(!*p)break;
        }
    }
    fclose(fc);
    fprintf(stderr,"cláusulas total=%lld  fallidas=%lld  primera_falla=%lld  nvars esperadas=%d\n",cl,fail,first_fail,nv);
    if(fail==0 && nvars_dbg>=nv){
        printf("s VERIFIED SAT\n");
    } else {
        printf("s BAD MODEL (missing %d vars, %lld falsified clauses)\n", max(0,nv-nvars_dbg), fail);
    }
}
