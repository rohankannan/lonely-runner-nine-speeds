"""Compile the optional partition estimator. It never creates evidence for a leaf."""
from pathlib import Path
import argparse,subprocess
base=Path(__file__).resolve().parents[1]
def make(nine=False,shift=True):
    code=(base/'tools/split_cost.cpp').read_text()
    src=(base/'sieve/lifts.cpp').read_text()
    if nine:
        src=src.replace('void dfs(const V&v,int m,int depth){',r'''
long long protectedCount=0,blocks=0;
bool protects(const V &v,int m){
    if(m<1224)return false;
    for(int j=0;j<9;j++)if(v[j]&1){
        int z=inv(v[j],m),out=0;
        for(int i=0;i<9;i++){
            int x=fold(1LL*v[i]*z,m);
            if(x>8){
                if(out){out=0;break;}
                out=x;
            }
        }
        if(9LL*(m/1224)*out>=m)return true;
    }
    return false;
}
void dfs(const V&v,int m,int depth){
    if(protects(v,m)){protectedCount++;return;}
''').replace('if(isShort(v,m,depth==0?1:2))','if(m>=616 && isShort(v,m,depth==0?1:2))')
        if not shift:src=src.replace('if(prune_odd>=2 && depth>=2)','if(false)')
        src=src.replace('for(;t<=m;t+=2){','for(int start=t;t<=m;t+=2){ if((t-start)%256==0)blocks++;')
        code=code.replace('auto previous=skip;', 'auto previous=skip; auto oldProtect=protectedCount; auto oldBlocks=blocks;')
        code=code.replace('long long cost=25+(skip-previous)*20;', 'long long cost=10+(skip-previous)*8+(protectedCount-oldProtect)*65+(blocks-oldBlocks)*18;')
        code=code.replace('(j==0?60:(j==1?91:60)+min(180,16*(m/256)))','(j==0?2:j==1?31:m>=616?65:32)')
        code=code.replace('<<" leaves="<<leaves','<<" protect="<<protectedCount<<" blocks="<<blocks<<" leaves="<<leaves')
    code=code.replace('#include "../sieve/lifts.cpp"',src)
    out=base/'formal/.lake'/('split9' if nine else 'splitcost')
    if not shift:out=Path(str(out)+'ns')
    subprocess.run(['clang++','-O3','-std=c++20','-x','c++','-','-o',out],input=code,text=True,check=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--nine',action='store_true')
    p.add_argument('--no-shift',action='store_true')
    args=p.parse_args()
    make(args.nine,not args.no_shift)
