#include <cstdio>
#include <cstring>
int main(){
    FILE*f=fopen("omega_infinity.cnf","r");char L[1<<20];
    long long cnt[10]={0};long long big=0;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='p'||L[0]=='c')continue;
        char*p=L;int x,n=0;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){if(n<8)cnt[n]++;else big++;n=0;}
            else n++;
            while(*p&&*p!=' '&&*p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    for(int i=0;i<8;i++)if(cnt[i])printf("tam%d: %lld\n",i,cnt[i]);
    printf(">=8: %lld\n",big);
    return 0;
}
