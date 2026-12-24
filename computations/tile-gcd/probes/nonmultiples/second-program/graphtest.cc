// Second program for the graph search of Section 9 (shares no code with skel.cc, check.py). stdin: planar_code from plantri.
// usage: graphtest p KA KB     p prime; KA: k up to this with p | n; KB: with p not | n; -1 switches a case off
// Vertices = horizontal lines, faces = vertical lines, edges = tiles, one edge = the board.
// Harmonic residues: one inverse of the reduced Laplacian L mod p. Case A needs L singular. In case B the board edge st has
// weight -1: L' = L - 2bb^T, so for invertible L there is a solution only if 2 b^T L^-1 b = 1, and it is L^-1 b.
// Everything else is exact. The equations "height = width" for k (or k+1) edges form a matrix whose rows have norm 2, one extra row
// has norm at most sqrt 6; so by Hadamard all minors are below 2^15 < Q, and ranks modulo the prime Q are the ranks over the rationals.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std; typedef long long ll; typedef vector<ll> V; typedef vector<V> Mt;
const ll Q=2147483647; int p,KA,KB;
int nv,nf,ne; int eu[64],ew[64],fl[64],fr[64]; // edge u->w, face on its left and right
vector<int> adj[32];
struct Cnt{ll sol=0,dist=0,lift=0,open=0,lowC=0,highC=0;}; int tag=0; map<array<int,4>,Cnt> T; ll graphs=0,singular=0,byE[64];
ll mod(ll a,ll m){a%=m;return a<0?a+m:a;}
ll inv(ll a,ll m){ll r=1,e=m-2;a=mod(a,m);for(;e;e>>=1,a=a*a%m)if(e&1)r=r*a%m;return r;}
// row-reduce modulo m; returns the pivots
vector<int> reduce(Mt&A,int n,ll m){vector<int> pv;size_t r=0;for(int c=0;c<n&&r<A.size();c++){size_t i=r;while(i<A.size()&&!A[i][c])i++;if(i==A.size())continue;swap(A[i],A[r]);ll v=inv(A[r][c],m);for(auto&x:A[r])x=x*v%m;
  for(i=0;i<A.size();i++)if(i!=r&&A[i][c]){ll g=m-A[i][c];for(int j=0;j<n;j++)A[i][j]=(A[i][j]+g*A[r][j])%m;}pv.push_back(c);r++;}A.resize(r);return pv;}
Mt kernel(Mt A,int n,ll m){auto pv=reduce(A,n,m);Mt K;vector<char> is(n,0);for(int c:pv)is[c]=1;for(int c=0;c<n;c++)if(!is[c]){V z(n,0);z[c]=1;for(size_t i=0;i<pv.size();i++)z[pv[i]]=mod(-A[i][c],m);K.push_back(z);}return K;}
void faces(){ // face to the left of each directed edge, following next-in-rotation
  static int f[32][32];for(int i=0;i<nv;i++)for(int j=0;j<nv;j++)f[i][j]=-1;nf=0;
  for(int i=0;i<nv;i++)for(int j:adj[i])if(f[i][j]<0){int a=i,b=j;while(f[a][b]<0){f[a][b]=nf;auto&N=adj[b];int t=find(N.begin(),N.end(),a)-N.begin();int c=N[(t+1)%N.size()];a=b;b=c;}nf++;}
  for(int e=0;e<ne;e++){fl[e]=f[eu[e]][ew[e]];fr[e]=f[ew[e]][eu[e]];}
  if(nv-ne+nf!=2){puts("not plane");exit(1);}}
ll determinant(Mt A){int n=A.size();ll d=1,prev=1;for(int i=0;i<n;i++){int q=i;while(q<n&&!A[q][i])q++;if(q==n)return 0;if(q!=i){swap(A[q],A[i]);d=-d;}for(int r=i+1;r<n;r++)for(int j=i+1;j<n;j++)A[r][j]=(ll)(((__int128)A[r][j]*A[i][i]-(__int128)A[r][i]*A[i][j])/prev);prev=A[i][i];}return n?d*prev:1;}
// conductance between s and t (vertices merged by id) is trees(G)/trees(G/st); sign of conductance-1; components without s are ignored
int againstOne(const vector<int>&id,const vector<int>&S,int s,int t){s=id[s];t=id[t];if(s==t)return 1;vector<int> comp={s};vector<char> in(nv,0);in[s]=1;for(size_t i=0;i<comp.size();i++)for(int e:S){int a=id[eu[e]],b=id[ew[e]];if(b==comp[i])swap(a,b);if(a==comp[i]&&!in[b]){in[b]=1;comp.push_back(b);}}
  if(!in[t])return -1;auto trees=[&](bool merge){vector<int> ix(nv,-1);int n=0;for(int c:comp)if(c!=s&&!(merge&&c==t))ix[c]=n++;Mt A(n,V(n,0));for(int e:S){int a=id[eu[e]],b=id[ew[e]];if(a==b||!in[a])continue;int x=ix[a],y=ix[b];if(x>=0)A[x][x]++;if(y>=0)A[y][y]++;if(x>=0&&y>=0)A[x][y]--,A[y][x]--;}return determinant(A);};
  ll d=trees(false)-trees(true);return (d>0)-(d<0);}
void test(char cs,int k,int board,const V&y){auto&C=T[{tag,ne,cs,k}];C.sol++;int n=nv+nf;vector<int> S;Mt R;
  auto row=[&](int e,int sg){V r(n,0);r[ew[e]]+=1;r[eu[e]]-=1;r[nv+fl[e]]-=sg;r[nv+fr[e]]+=sg;return r;};
  for(int e=0;e<ne;e++)if(y[eu[e]]!=y[ew[e]]){R.push_back(row(e,e==board?-1:1));if(e!=board)S.push_back(e);}
  Mt M=R;for(auto&r:M)for(auto&x:r)x=mod(x,Q);Mt B=kernel(M,n,Q); // basis of the real solutions, seen modulo Q
  auto form=[&](int a,int b){V f;for(auto&z:B)f.push_back(mod(z[a]-z[b],Q));return f;};auto zero=[](const V&f){return all_of(f.begin(),f.end(),[](ll x){return x==0;});};
  vector<V> seen;for(int e=0;e<ne;e++){V h=form(ew[e],eu[e]);if(zero(h))return;if(y[eu[e]]==y[ew[e]]){if(zero(form(nv+fl[e],nv+fr[e])))return;continue;}if(e==board)continue;V g=h;for(auto&x:g)x=mod(-x,Q);for(auto&s:seen)if(s==h||s==g)return;seen.push_back(h);}
  C.dist++;
  // residues of the faces
  V r(n,0);for(int i=0;i<nv;i++)r[i]=y[i];vector<char> kn(nf,0);kn[0]=1;for(int go=1;go;){go=0;for(int e=0;e<ne;e++){ll d=(y[ew[e]]-y[eu[e]])*(e==board?-1:1);if(kn[fr[e]]&&!kn[fl[e]]){r[nv+fl[e]]=mod(r[nv+fr[e]]+d,p);kn[fl[e]]=go=1;}else if(kn[fl[e]]&&!kn[fr[e]]){r[nv+fr[e]]=mod(r[nv+fl[e]]-d,p);kn[fr[e]]=go=1;}else if(kn[fl[e]]&&mod(r[nv+fl[e]]-r[nv+fr[e]]-d,p)){puts("face residues inconsistent");exit(1);}}}
  // lift: r is the reduction of an integer solution iff every integer vector in the rational span of the rows is orthogonal to r modulo p.
  // Take independent rows and enlarge the lattice until they are independent modulo p.
  Mt I,H;for(auto&x:R){Mt t=H;V z=x;for(auto&a:z)a=mod(a,Q);t.push_back(z);if(reduce(t,n,Q).size()>H.size()){H=t;I.push_back(x);}}
  for(;;){int m=I.size();Mt tr(n,V(m));for(int i=0;i<m;i++)for(int j=0;j<n;j++)tr[j][i]=mod(I[i][j],p);Mt K=kernel(tr,m,p);if(K.empty())break;V c=K[0];int at=-1;V s(n,0);for(int i=0;i<m;i++){if(c[i]>p/2)c[i]-=p;if(c[i])at=i;for(int j=0;j<n;j++)s[j]+=c[i]*I[i][j];}for(auto&x:s){if(x%p){puts("bug");exit(1);}x/=p;}I[at]=s;}
  for(auto&x:I){ll s=0;for(int j=0;j<n;j++)s+=mod(x[j],p)*r[j];if(s%p)return;}
  C.lift++;
  if(cs=='B'){vector<int> id(nv);for(int i=0;i<nv;i++)id[i]=i;int lo=againstOne(id,S,eu[board],ew[board]);for(int go=1;go;){go=0;for(int e=0;e<ne;e++)if(y[eu[e]]==y[ew[e]]){int a=id[eu[e]],b=id[ew[e]];if(a!=b){for(auto&x:id)if(x==b)x=a;go=1;}}}int hi=againstOne(id,S,eu[board],ew[board]);
    if(lo>=0){C.highC++;return;}if(hi<=0){C.lowC++;return;}}
  C.open++;printf("OPEN p=%d %c k=%d board=%d heights",p,cs,k,board);for(int i=0;i<nv;i++)printf(" %lld",y[i]);printf(" edges");for(int e=0;e<ne;e++)printf(" %d-%d",eu[e],ew[e]);puts("");}
int nonzero(const V&y){int k=0;for(int e=0;e<ne;e++)k+=y[eu[e]]!=y[ew[e]];return k;}
template<class G>void span(const Mt&K,G g){int d=K.size(),n=nv;for(int lead=0;lead<d;lead++){ll N=1;for(int i=lead+1;i<d;i++)N*=p;for(ll q=0;q<N;q++){V z=K[lead];ll t=q;for(int i=lead+1;i<d;i++,t/=p)if(t%p)for(int j=0;j<n;j++)z[j]=(z[j]+t%p*K[i][j])%p;g(z);}}} // one vector from each line
void report(){
 printf("p=%d KA=%d KB=%d graphs %lld singular %lld |",p,KA,KB,graphs,singular);for(int e=0;e<64;e++)if(byE[e])printf(" e%d:%lld",e,byE[e]);puts("");
 for(auto&[a,C]:T){if(a[0])printf("p%s%d ",a[0]>=29?">=":"",a[0]);printf("e%d %c k=%d solutions %lld different %lld lift %lld | conductance >=1 always %lld, <=1 always %lld, open %lld\n",a[1],a[2],a[3],C.sol,C.dist,C.lift,C.highC,C.lowC,C.open);}}
int main(int,char**v){p=atoi(v[1]);KA=atoi(v[2]);KB=atoi(v[3]);char hd[15];if(fread(hd,1,15,stdin)!=15){puts("no input");return 1;}int c;ll half=inv(2,p);
 while((c=getchar())!=EOF){nv=c;ne=0;for(int i=0;i<nv;i++){adj[i].clear();int x;while((x=getchar())>0){adj[i].push_back(x-1);if(x-1>i){eu[ne]=i;ew[ne++]=x-1;}}}graphs++;byE[ne]++;bool f=false;auto need=[&]{if(!f)faces();f=true;};
  int n=nv-1; // last vertex has height 0
  static int A[32][64];for(int i=0;i<n;i++)for(int j=0;j<2*n;j++)A[i][j]=j==n+i;for(int i=0;i<n;i++){A[i][i]=adj[i].size()%p;for(int j:adj[i])if(j<n)A[i][j]=p-1;}
  bool ok=true;static int iv[256];if(!iv[1])for(int i=1;i<p;i++)iv[i]=inv(i,p);
  for(int i=0;i<n&&ok;i++){int q=i;while(q<n&&!A[q][i])q++;if(q==n){ok=false;break;}if(q!=i)for(int j=0;j<2*n;j++)swap(A[q][j],A[i][j]);int g=iv[A[i][i]];for(int j=i;j<2*n;j++)A[i][j]=A[i][j]*g%p;for(int r=0;r<n;r++)if(r!=i&&A[r][i]){int h=p-A[r][i];for(int j=i;j<2*n;j++)A[r][j]=(A[r][j]+h*A[i][j])%p;}}
  if(ok){if(KB<0)continue;for(int e=0;e<ne;e++){int s=eu[e],t=ew[e];auto I=[&](int i,int j){return i<n&&j<n?A[i][n+j]:0;};if(mod(I(s,s)+I(t,t)-I(s,t)-I(t,s),p)!=half)continue;V y(nv,0);for(int i=0;i<n;i++)y[i]=mod(I(i,s)-I(i,t),p);int k=nonzero(y)-1;if(k<=KB){need();test('B',k,e,y);}}}
  else{singular++;auto lap=[&](int bd){Mt L(n,V(nv,0));for(int e=0;e<ne;e++){int a=eu[e],b=ew[e];ll w=e==bd?p-1:1;if(a<n){L[a][a]+=w;L[a][b]-=w;}if(b<n){L[b][b]+=w;L[b][a]-=w;}}for(auto&r:L){r[nv-1]=0;for(auto&x:r)x=mod(x,p);}Mt K=kernel(L,nv,p);Mt out;for(auto&z:K)if(!z[nv-1])out.push_back(z);return out;}; // the free last coordinate gives one basis vector, dropped
   if(KA>=0)span(lap(-1),[&](const V&y){int k=nonzero(y);if(k<=KA&&k<ne){need();test('A',k,-1,y);}});
   if(KB>=0)for(int e=0;e<ne;e++)span(lap(e),[&](const V&y){if(y[eu[e]]==y[ew[e]])return;int k=nonzero(y)-1;if(k<=KB){need();test('B',k,e,y);}});}
 }
 report();
}
