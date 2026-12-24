// stdin: planar_code. For each number of edges prints the number of graphs and the sum of 4E/|Aut| (= number of rooted plane graphs).
#include <cstdio>
#include <vector>
#include <map>
using namespace std;
int nv,deg[32],a[32][32],pos[32][32];
int main(){char h[15];if(fread(h,1,15,stdin)!=15)return 1;int c;map<int,pair<long long,long long>> R;vector<int> ref,cur;
 while((c=getchar())!=EOF){nv=c;int E=0;for(int i=0;i<nv;i++){deg[i]=0;int x;while((x=getchar())>0){pos[i][x-1]=deg[i];a[i][deg[i]++]=x-1;E++;}}
  int aut=0;ref.clear();
  for(int i=0;i<nv;i++)for(int j=0;j<deg[i];j++)for(int dir=1;dir>=-1;dir-=2){ // breadth-first code from the flag (i, j, dir)
    int num[32],ord[32],from[32],n=1;for(int q=0;q<nv;q++)num[q]=-1;num[i]=0;ord[0]=i;from[0]=j;bool same=true;size_t at=0;cur.clear();
    for(int q=0;q<n&&same;q++){int v=ord[q];for(int s=0,p=from[q];s<deg[v]&&same;s++,p=(p+dir+deg[v])%deg[v]){int w=a[v][p];if(num[w]<0){num[w]=n;from[n]=pos[w][v];ord[n++]=w;}cur.push_back(num[w]);if(!ref.empty()&&cur[at]!=ref[at])same=false;at++;}if(same){cur.push_back(-1);if(!ref.empty()&&cur[at]!=-1+0*ref[at])same=false;else if(!ref.empty()&&ref[at]!=-1)same=false;at++;}}
    if(ref.empty()){ref=cur;aut=1;}else if(same)aut++;}
  auto&r=R[E/2];r.first++;r.second+=2*E/aut;if(2*E%aut){puts("aut?");return 1;}}
 for(auto&[e,r]:R)printf("v %d e %d graphs %lld rooted %lld\n",nv,e,r.first,r.second);}
