// Estimate work in milliseconds for the kernel proof generator. Cost
// estimates affect chunking only. No decisions are trusted by Lean.
#define main old_census_main
#include "../sieve/lifts.cpp"
#undef main

using Word=__uint128_t;
constexpr int MaxW=120;
Word adj[MaxW],grid[MaxW];
int inverseTable[MaxW],ratioMin[MaxW][MaxW],width,cut;
int path[9],b0;
long long termCount,dups,pairsCount,branches,largest;
int pick(Word x){
    assert(x!=0);
    return (u64)x ? __builtin_ctzll((u64)x) : 64+__builtin_ctzll((u64)(x>>64));
}
bool omit(const V& v,Word bits){
    for(int i=0;i<K;i++){
        if(v[i]<2 || !(bits>>(fold(b0*v[i],p)) &1))continue;
        V u{};
        for(int j=0;j<K;j++)u[j]=fold(v[j]*inverseTable[v[i]],p);
        sort(u.begin(),u.begin()+K);
        for(int j=K-1;j>=0;j--){
            if(u[j]<v[j])return true;
            if(u[j]>v[j])break;
        }
    }
    return false;
}
long long leafCost(Word bits){
    V v{};
    copy_n(path,K,v.begin());
    sort(v.begin(),v.begin()+K);
    if(omit(v,bits)){dups++;return 12;}
    termCount++;
    long long before[18];copy_n(cnt,18,before);
    auto previous=skip;
    dfs(v,p,0);
    long long cost=25+(skip-previous)*20;
    for(int j=0;j<=16;j++){
        int m=p<<j;
        cost+=(cnt[j]-before[j])*(j==0?60:(j==1?91:60)+min(180,16*(m/256)));
    }
    largest=max(largest,cost);
    return cost;
}
Word last(Word t,Word a){
    while(t && a){a&=~grid[pick(t)];t&=t-1;}
    return a;
}
long long walk(int n,Word t,Word a,Word bits){
    if(n==0)return leafCost(bits);
    branches++;
    Word viable=n==1?last(t,a):t?(a&~grid[pick(t)]):a;
    long long cost=2;
    bool any=false;
    if(n==2)pairsCount++;
    long long sub[MaxW];int len=0;
    for(;viable;viable&=viable-1){
        int i=pick(viable);path[K-n]=i;
        Word bit=Word(1)<<i;
        if(n==2 && !any)any=last(t&grid[i],a)!=0;
        long long c=walk(n-1,t&grid[i],a&adj[i],bits|bit);
        a^=bit;
        sub[len++]=c;cost+=c;
    }
    if(n==2 && !any)cost=8;
    if(cost>cut || n==K-2){
        for(int j=1;j<K-n;j++)cout<<(j==1?"":",")<<path[j];
        cout<<" "<<cost;
        if(cost>cut)for(int j=0;j<len;j++)cout<<" "<<sub[j];
        cout<<"\n";
    }
    return cost;
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    K=atoi(argv[1]);p=atoi(argv[2]);cut=atoi(argv[3]);
    assert(7<=K&&K<=9&&p>10&&p<2*MaxW);
    width=p/2+1;A=K==8?2:1;B=K==8?17:K==9?9:K+1;R=K==8?68:K==9?77:28;
    maxdepth=16;prune_odd=2;init();
    Word all=(Word(1)<<width)-2;
    for(int i=1;i<width;i++){
        inverseTable[i]=inv(i,p);
        for(int j=1;j<width;j++)if(B*fold(i*j,p)>=A*p)grid[i]|=Word(1)<<j;
    }
    for(int i=1;i<width;i++)for(int j=1;j<width;j++)
        ratioMin[i][j]=min(fold(i*inverseTable[j],p),fold(j*inverseTable[i],p));
    long long total=0;
    for(int b=2;b<width;b++){
        if(ratioMin[1][b]<b)continue;
        b0=b;path[0]=1;path[1]=b;
        for(int i=1;i<width;i++){
            adj[i]=0;
            for(int j=1;j<width;j++)if(i==j || ratioMin[i][j]>=b)adj[i]|=Word(1)<<j;
        }
        total+=walk(K-2,grid[1]&grid[b],all&adj[1]&adj[b],(Word(1)<<b)|2);
    }
    cerr<<K<<"/"<<p<<" cost="<<total<<" max="<<largest<<" rows="<<termCount
        <<" dup="<<dups<<" pairs="<<pairsCount<<" branch="<<branches<<" lifts=";
    for(int j=0;cnt[j];j++)cerr<<cnt[j]<<",";
    cerr<<" leaves="<<leaves<<"\n";
    return leaves?1:0;
}
