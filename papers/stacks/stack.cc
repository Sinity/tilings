// Verify conjectured heights increasingly. Work capped globally, single thread.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cassert>
using Mask=std::uint64_t;
struct Block {int x,s;};
int bound[62],height[61],n,best,depth;
Block path[62],answer[62];
unsigned long long calls=0,limit;
int areas[4][65536];
int area(Mask m){
    return areas[0][m&65535]+areas[1][(m>>16)&65535]+areas[2][(m>>32)&65535]+areas[3][m>>48];
}
bool exhausted=false;
// At smaller widths the best height without the full-width square is
// exactly bound[w]-w, since that square can be inserted or removed at the base.
bool impossible(int w,int d,Mask freeSizes){
    if(w<n && bound[w]-((freeSizes>>(w-1))&1 ? 0 : w)<d)return true;
    const Mask m=freeSizes&((Mask(1)<<w)-1);
    return area(m)<w*d;
}
void dfs(int used,Mask freeSizes) {
    if(++calls>limit){exhausted=true;return;}
    int goal=std::max(best+1,bound[n]);
    int iw=100,ix=0,level=0,low=100000;
    Mask candidates=0;
    for(int x=0;x<n;) {
        const int h=height[x];
        int end=x+1;
        while(end<n && height[end]==h)++end;
        low=std::min(low,h);
        if(h<goal){
            const int z=std::min({x?height[x-1]:goal,end<n?height[end]:goal,goal});
            if(z>h){
                const int w=end-x;
                // This entire plateau has to rise to z before an outside square can help it.
                if(impossible(w,z-h,freeSizes))return;
                if(w<iw){iw=w;ix=x;level=h;candidates=freeSizes&((Mask(1)<<w)-1);}
            }
        }
        x=end;
    }
    if(iw==100){
        assert(low>=goal);
        best=low;depth=used;
        std::copy(path,path+used,answer);
        if(best==bound[n])dfs(used,freeSizes); // same prefix may extend higher
        return;
    }
    while(candidates){
        const int s=64-__builtin_clzll(candidates);
        const Mask bit=Mask(1)<<(s-1);
        candidates^=bit;
        // The remainder is immediately another local minimum.
        if(s<iw) {
            const int z=std::min({level+s,ix+iw<n?height[ix+iw]:goal,goal});
            if(impossible(iw-s,z-level,freeSizes^bit)) continue;
        }
        std::fill(height+ix,height+ix+s,level+s);
        path[used]={ix,s};
        dfs(used+1,freeSizes^bit);
        std::fill(height+ix,height+ix+s,level);
        if(exhausted||best>bound[n])return;
    }
}
int main(int argc,char **argv){
    assert(argc==2);
    limit=std::strtoull(argv[1],nullptr,10);
    for(int i=1;i<=61;i++)if(std::scanf("%d",&bound[i])!=1)return 2;
    for(int i=0;i<4;i++)for(unsigned j=1;j<65536;j++){
        int s=i*16+1+__builtin_ctz(j);
        areas[i][j]=areas[i][j&(j-1)]+s*s;
    }
    for(n=1;n<=61;n++){
        const auto start=calls;
        best=0;depth=0;
        std::fill(height,height+n,n);
        path[0]={0,n};
        dfs(1,(Mask(1)<<(n-1))-1);
        std::printf("%d %d %llu %s",n,best,calls-start,
            best>bound[n]?"higher":exhausted?"limit":best==bound[n]?"exact":"lower");
        for(int j=0;j<depth;j++)std::printf(" %d,%d",answer[j].x,answer[j].s);
        std::puts("");
        if(exhausted||best!=bound[n])break;
    }
}

