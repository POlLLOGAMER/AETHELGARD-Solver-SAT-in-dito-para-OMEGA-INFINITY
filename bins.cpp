#include <cstdio>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std;
int main(){
    FILE*f=fopen("omega_infinity.cnf","r");char L[1<<20];
    int nv;long long nc;
    vector<pair<int,int>> bins; // (lit_a, lit_b) como enteros con signo
    vector<int> units;
    vector<vector<int>> goal;
    vector<int> cur;
    while(fgets(L,sizeof(L),f)){
        if(L[0]=='c')continue;
        if(L[0]=='p'){sscanf(L,"p cnf %d %lld",&nv,&nc);continue;}
        char*p=L;int x,n=0;
        while(sscanf(p,"%d",&x)==1){
            if(x==0){
                if(n==1)units.push_back(cur[0]);
                else if(n==2)bins.emplace_back(cur[0],cur[1]);
                else if(n>2&&(int)cur.size()>(int)goal.size()) goal=cur;
                cur.clear();n=0;
            } else {cur.push_back(x);n++;}
            while(*p&&*p!=' '&&*p!='\n')p++;
            while(*p==' '||*p=='\r'||*p=='\t')p++;
            if(!*p)break;
        }
    }
    fclose(f);
    printf("units=%d  bins=%d  goal=%zu\n",(int)units.size(),(int)bins.size(),goal.size());
    // Clasificar bins: las equivalencias (a,b) y (-a,-b) son a↔b
    unordered_map<uint64_t,int> bset;
    auto key=[](int a,int b)->uint64_t{
        if(a>b)swap(a,b);return (uint64_t)(uint32_t)(a+320000)*1000000ull+(uint32_t)(b+320000);
    };
    for(auto&p:bins)bset[key(p.first,p.second)]=1;
    int eq=0,imp=0;
    vector<pair<int,int>> eqs;
    for(auto&p:bins){
        int a=p.first,b=p.second;
        if(bset.count(key(-a,-b))){eq++;if(a<b)eqs.emplace_back(a,b);}
        else imp++;
    }
    // Contar parejas únicas de equivalencia
    sort(eqs.begin(),eqs.end());eqs.erase(unique(eqs.begin(),eqs.end()),eqs.end());
    printf("equivalencias únicas a↔b = %d  (pares de bins) / bins tot=%d\n",(int)eqs.size(),(int)bins.size());
    return 0;
}
