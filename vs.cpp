#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
int main(int argc, char** argv){
    int nv_decl=0;
    {
        FILE* fc=fopen(argv[1],"r");
        char ln[256];
        while(fgets(ln,sizeof(ln),fc)){
            if(ln[0]=='p'){sscanf(ln,"p cnf %d %*d",&nv_decl);break;}
        }
        fclose(fc);
    }
    vector<char> as(nv_decl+2,0);
    {
        FILE* fm=fopen(argv[2],"r");
        int c,x=0; bool neg=false,inNum=false,vseen=false;
        while((c=fgetc(fm))!=EOF){
            if(c=='v'){vseen=true;continue;}
            if(!vseen){if(c=='\n')vseen=false;continue;}
            if(c=='-'){neg=true;continue;}
            if(c>='0'&&c<='9'){x=x*10+(c-'0');inNum=true;continue;}
            if(inNum){
                int lit = neg?-x:x;
                if(x!=0){
                    int v=lit<0?-lit:lit;
                    if(v<=nv_decl) as[v] = lit>0?1:0;
                }
                x=0;neg=false;inNum=false;
            }
            if(c=='\n')vseen=false;
        }
        fclose(fm);
    }
    int asg=0; for(int i=1;i<=nv_decl;i++) asg+=(as[i]|1)?0:0; (void)asg;

    // Verificación streaming de cláusulas
    FILE* fc=fopen(argv[1],"r");
    static char buf[64<<20];
    long long cl=0,fail=0;
    vector<int> clause; clause.reserve(64);
    while(fgets(buf,sizeof(buf),fc)){
        if(buf[0]=='c'||buf[0]=='p')continue;
        char*p=buf; int y;
        while(sscanf(p,"%d",&y)==1){
            if(y==0){
                cl++;
                bool ok=false;
                for(int l:clause){
                    int v=l<0?-l:l;
                    char a=as[v];
                    if((l>0&&a==1)||(l<0&&a==0)){ok=true;break;}
                }
                if(!ok){
                    if(fail<3){
                        fprintf(stderr,"FALLA cláusula %lld (tam %zu): ",cl,clause.size());
                        for(size_t i=0;i<clause.size();i++){
                            int l=clause[i]; int v=l<0?-l:l;
                            fprintf(stderr,"%d(v=%d) ",l,(int)as[v]);
                        }
                        fprintf(stderr,"\n");
                    }
                    fail++;
                }
                clause.clear();
            } else clause.push_back(y);
            while(*p && *p!=' ' && *p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(fc);
    fprintf(stderr,"\ncláusulas=%lld fallas=%lld\n",cl,fail);
    if(fail==0) printf("s VERIFIED SAT\n");
    else        printf("s BAD (%lld fallas)\n",fail);
    return fail?1:0;
}
