// Prime-modulus exploration. Fold ±, scale a pair to (1,b) with
// minimum b. Filter every remaining pair by that lower bound.
// The support is distinct and has size at most K. Include every
// completion of an already covered set. No guessing of a minimal support.
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cassert>
#include <string>
using namespace std;
using u64=uint64_t;
constexpr int LIM=300;
constexpr int N=9;
int p,m,K,aa,bb;
inline int fold(int x){ x%=p;return min(x,p-x); }
struct Bits{
  u64 w[5]={};
  void put(int i){w[i/64]|=u64(1)<<(i%64);}
  bool any()const{return w[0]|w[1]|w[2]|w[3]|w[4];}
  int pop()const{int s=0;for(u64 x:w)s+=__builtin_popcountll(x);return s;}
  int first()const{for(int i=0;i<5;i++)if(w[i])return i*64+__builtin_ctzll(w[i]);return -1;}
  void clear(int i){w[i/64]&=~(u64(1)<<(i%64));}
  Bits operator&(const Bits&b)const{Bits z;for(int i=0;i<5;i++)z.w[i]=w[i]&b.w[i];return z;}
  Bits sub(const Bits&b)const{Bits z;for(int i=0;i<5;i++)z.w[i]=w[i]&~b.w[i];return z;}
};
int inv[LIM+1],pair_ratio[LIM+1][LIM+1];
Bits good[LIM+1],compat[LIM+1],badAt[LIM+1];
array<int,9> st;
long long visited[10],witnessless[10];
bool output=true;
int rootB;
void emit(int k){
    // Eliminating duplicates by requiring projective minimality.
    auto s=st;
    sort(s.begin(),s.begin()+k);
    for(int i=1;i<k;i++){
        array<int,9> tmp{};
        for(int j=0;j<k;j++)tmp[j]=fold(inv[s[i]]*s[j]);
        sort(tmp.begin(),tmp.begin()+k);
        if(lexicographical_compare(tmp.begin(),tmp.begin()+k,s.begin(),s.begin()+k))return;
    }
    witnessless[k]++;
    if(output){
        cout << p;
        for(int i=0;i<k;i++)cout<<" "<<s[i];
        cout<<"\n";
    }
}
void extend(int k,Bits allowed){
    emit(k);
    if(k==K)return;
    while(allowed.any()){
        int v=allowed.first();allowed.clear(v);
        st[k]=v;
        extend(k+1,allowed&compat[v]);
    }
}
int torder[LIM+1];
void dfs(int k,Bits allowed,Bits rem){
    visited[k]++;
    if(!rem.any()){extend(k,allowed);return;}
    if(k==K||!allowed.any())return;
    int l=K-k;
    if(l<=2){
        // A neighbor must cover the first remaining time.
        if(l==1){
            Bits avail=allowed;
            while(rem.any()){
                int t=rem.first();rem.clear(t);
                avail=avail&badAt[t];
                if(!avail.any())return;
            }
            while(avail.any()){
                int v=avail.first();avail.clear(v);
                st[k]=v;emit(k+1);
            }
            return;
        }
    }
    int t=rem.first();
    Bits avail=allowed&badAt[t];
    while(avail.any()){
        int v=avail.first();
        avail.clear(v);allowed.clear(v);
        st[k]=v;
        dfs(k+1,allowed&compat[v],rem&good[v]);
    }
}
int main(int argc,char**argv){
    auto start=chrono::steady_clock::now();
    if(argc<5)return 2;
    p=atoi(argv[1]);K=atoi(argv[2]);aa=atoi(argv[3]);bb=atoi(argv[4]);
    if(argc>5)output=false;
    m=p/2;assert(m<=LIM && K<=N && K>=2 && p%2==1);
    for(int x=1;x<=m;x++){
        for(int t=1;t<=m;t++){
            int z=fold(t*x);
            if(z==1)inv[x]=t;
            if(z*bb>=aa*p)good[x].put(t);
            else badAt[t].put(x);
        }
        assert(inv[x]!=0);
    }
    for(int x=1;x<=m;x++)for(int y=1;y<=m;y++)
        pair_ratio[x][y]=min(fold(x*inv[y]),fold(y*inv[x]));
    st[0]=1;
    assert(good[1].any());
    for(int b=2;b<=m;b++){
        if(pair_ratio[1][b]<b)continue;
        rootB=b;st[1]=b;
        Bits allowed;
        for(int x=b+1;x<=m;x++){
            compat[x]={};
            if(min(pair_ratio[1][x],pair_ratio[b][x])<b)continue;
            allowed.put(x);
            for(int y=b+1;y<=m;y++)if(x!=y && pair_ratio[x][y]>=b)compat[x].put(y);
        }
        dfs(2,allowed,good[1]&good[b]);
    }
    cerr<<p<<" # ";
    for(int i=2;i<=K;i++)cerr<<visited[i]<<"/"<<witnessless[i]<<" ";
    cerr<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
}
