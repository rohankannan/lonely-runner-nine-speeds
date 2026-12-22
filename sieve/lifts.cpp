// Independent prime-support lifting test for a lower bound a/b.
// Requires: (i) a primitive tuple with nonzero residues mod p,
// (ii) every independent rational plane through the tuple has loneliness
// at least a/b + 1/(2R). Branches are eliminated by actual grid times,
// by full-order small modular vectors and, optionally, by the one-odd lemma.
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <sstream>
#include <cassert>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <string>
#include <set>
using namespace std;
using u64=uint64_t;
constexpr int MAXN=9;
using V=array<int,MAXN>;
long long cnt[24]={},covers[24]={},small[24]={},leaves=0,eq=0,skip=0;
int p=0,K,A,B,R,maxdepth,prune_odd=0;
int fold(long long x,int m){x%=m;return min<long long>(x,m-x);}
int inv(int x, int m){
    long long a=1,b=0,mod=m;
    while(m){int t=x/m;x-=m*t;swap(x,m);a-=b*t;swap(a,b);}
    assert(x==1);return int((a%mod+mod)%mod);
}
struct Mask{
    u64 a[8];
    bool any(int words)const{u64 w=0;for(int i=0;i<words;i++)w|=a[i];return w;}
    void exclude(const Mask&b,int words){for(int i=0;i<words;i++)a[i]&=~b.a[i];}
    void del(int i){a[i/64]&=~(u64(1)<<(i%64));}
    bool get(int i)const{return a[i/64]>>(i%64)&1;}
    void add(int i){a[i/64]|=u64(1)<<(i%64);}
};
Mask cube[19683]; // ternary digits: 0 unrestricted, 1 require low, 2 require high
Mask allowedFirst,allowedOther;
void init(){
    for(int j=0;j<1<<K;j++){
        allowedFirst.add(j);
        if(j<1<<(K-1))allowedOther.add(j);
        for(int mask=0;mask<(1<<K);mask++){
            int code=0;
            for(int i=K-1;i>=0;i--)code=3*code+((mask>>i&1)?1+(j>>i&1):0);
            cube[code].add(j);
        }
    }
}
void normalize(V&v,int m){
    int i=0;while(i<K && !(v[i]&1))++i;
    assert(i<K);swap(v[0],v[i]);
    int mul=inv(v[0],m);
    for(int j=0;j<K;j++)v[j]=fold(1LL*v[j]*mul,m);
    assert(v[0]==1);
    sort(v.begin()+1,v.begin()+K);
}
bool admissible(const V&v){
    if(!v[0] || adjacent_find(v.begin(),v.begin()+K)!=v.begin()+K)return false;
    if(K!=9)return true;
    for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)
        if(binary_search(v.begin(),v.begin()+K,v[a]+v[b]))return false;
    return true;
}
bool exactGood(const V&v){
    for(int i=0;i<K;i++){
        int q=B*v[i];
        for(int a=A; a<=q/2; a+=B){
            int j=0;
            for(;j<K;j++)if(fold(1LL*a*v[j],q)<A*v[i])break;
            if(j==K)return true;
        }
    }
    return false;
}
void show(const V&v,int m,string tag){
    cout<<tag<<" "<<p<<" "<<m;
    for(int i=0;i<K;i++) cout<<" "<<v[i];
    cout<<"\n";
}
void auditShort(V w,int m){
    sort(w.begin(), w.begin()+K);
    if(!admissible(w))return;
    int d=0;for(int i=0;i<K;i++)d=gcd(d,w[i]);
    for(int i=0;i<K;i++)w[i]/=d;
    if(!exactGood(w)){
        if(K==8 && w==V{1,2,3,4,5,6,7,8,0}){eq++;return;}
        leaves++;show(w,m,"candidate");
    }
}
// v[0]=1. Since all residues are nonzero on input mod p, so are
// the entries at all lifts. The true tuple can be a signed permutation.
bool isShort(const V&v,int m,int step){
    int top=m/R;
    if(!top)return false;
    for(int t=1;t<=top;t+=step){
        V w{};w[0]=t;
        int j=K-1;
        for(;j>=1;j--){
            w[j]=fold(1LL*t*v[j],m);
            if(w[j]>top)break;
        }
        if(!j){auditShort(w,m);return true;}
    }
    return false;
}
void dfs(const V&v,int m,int depth){
    cnt[depth]++;
    if(prune_odd>=2 && depth>=2){
        int vals[9];
        for(int i=0;i<K;i++)vals[i]=__builtin_ctz(v[i]);
        for(int d=2;d<=depth;d++){
            int cost=0;
            for(int i=0;i<K;i++)if(vals[i]<d)
                cost+=(((2*A<<(d-vals[i]))+B-1)/B)<<vals[i];
            if(cost<(1<<d)){skip++;return;}
        }
    }
    if(isShort(v,m,depth==0?1:2)){small[depth]++;return;}
    if(depth==maxdepth){leaves++;if(leaves<=20)show(v,m,"unresolved");if(leaves>50)exit(9);return;}
    int lo=(2*A*m+B-1)/B;
    int offset=(depth!=0);
    Mask mask=offset?allowedOther:allowedFirst;
    int nbits=1<<(K-offset),words=(nbits+63)/64;
    // Symmetric treatment of the two possible lifts of every nonfixed residue.
    // For even m, multiplication by 1+m interchanges the lifts of 1,
    // so take the first lift of v[0] to be 1.
    V z{},step{};
    int t=offset?(lo|1):1;
    for(int i=offset;i<K;i++){
        z[i]=(1LL*v[i]*t)%(2*m);
        step[i]=2*v[i];
    }
    for(;t<=m;t+=2){
        int code=0;
        for(int i=K-1;i>=offset;i--){
            int x=z[i];
            // Both residue endpoints are acceptable.
            int f=(x<lo || x>2*m-lo)?2:((x>m-lo && x<m+lo)?1:0);
            code=code*3+f;
            x+=step[i];z[i]=x>=2*m?x-2*m:x;
        }
        mask.exclude(cube[code],words);
        if(!mask.any(words)){covers[depth]++;return;}
    }
    for(int base=0;base<words;base++){
        for(u64 y=mask.a[base];y;y&=y-1){
            int j=(64*base+__builtin_ctzll(y))<<offset;
            V w=v;
            int odd=0;
            for(int i=0;i<K;i++){w[i]=(j>>i&1)?m-w[i]:w[i];odd+=w[i]&1;}
            if(!odd || (prune_odd && odd==1)){skip++;continue;}
            if(!offset)normalize(w,2*m);
            else sort(w.begin()+1,w.begin()+K);
            dfs(w,2*m,depth+1);
        }
    }
}
void multi(const V&s,int k,int n,int first,V&t){
    if(n==K){
        auto v=t;sort(v.begin(),v.begin()+K);
        assert(v[0]==1);
        dfs(v,p,0);return;
    }
    for(int i=first;i<k;i++){
        t[n]=s[i];multi(s,k,n+1,i,t);
    }
}
int main(int argc,char**argv){
    if(argc!=7)return 2;
    K=atoi(argv[1]);A=atoi(argv[2]);B=atoi(argv[3]);R=atoi(argv[4]);maxdepth=atoi(argv[5]);prune_odd=atoi(argv[6]);
    assert(2<=K && K<=9 && R>=2 && 4*A<=B && A>0 && maxdepth<20);
    auto start=chrono::steady_clock::now();
    init();
    string line;
    while(getline(cin,line)){
        istringstream row(line);int q;
        if(!(row>>q))return 3;
        if(!p)p=q;
        assert(p==q && (1LL*p<<maxdepth)<200000000);
        int k=0,x;V s{};
        while(row>>x){assert(k<K);s[k++]=x;}
        assert(k>=2&&s[0]==1&&s[k-1]<=q/2);
        auto t=s;multi(s,k,k,0,t);
    }
    cerr<<p<<" K="<<K<<" odd="<<prune_odd<<" ";
    for(int i=0;cnt[i];i++)cerr<<cnt[i]<<"/"<<small[i]<<" ";
    cerr<<"exempt="<<eq<<" skip="<<skip<<" leaves="<<leaves<<" t="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
    return leaves?1:0;
}
