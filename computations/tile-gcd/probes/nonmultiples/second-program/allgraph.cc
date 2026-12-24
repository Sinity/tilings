// The graph search for all primes p >= 5 at once. stdin: planar_code. usage: allgraph KA KB
// tau = number of spanning trees, D_e = tau - 2 (trees containing e). For p not dividing tau there is a solution with board e exactly
// when p | D_e, and it is unique up to a factor; for p | tau the kernels are computed. The tests are those of graphtest.cc.
// Numbers of trees are at most binom(24,12) < 2^31 - 1 = Q, so L^-1 modulo Q gives tau * L^-1 exactly.
#define main graphtest_main
#include "graphtest.cc"
#undef main
#include <set>
const int B=3000000; static int spf[B];
int main(int,char**v){KA=atoi(v[1]);KB=atoi(v[2]);for(int i=2;i<B;i++)if(!spf[i])for(int j=i;j<B;j+=i)if(!spf[j])spf[j]=i;
 auto primes=[&](ll x){vector<int> r;x=llabs(x);if(x>=B){puts("too large");exit(1);}while(x>1){int q=spf[x];if(q>=5)r.push_back(q);while(x%q==0)x/=q;}return r;};
 char hd[15];if(fread(hd,1,15,stdin)!=15){puts("no input");return 1;}int c;ll zeroD=0,generic=0,bigp=0;
 while((c=getchar())!=EOF){nv=c;ne=0;for(int i=0;i<nv;i++){adj[i].clear();int x;while((x=getchar())>0){adj[i].push_back(x-1);if(x-1>i){eu[ne]=i;ew[ne++]=x-1;}}}graphs++;byE[ne]++;bool f=false;
  int n=nv-1;static ll A[32][64];for(int i=0;i<n;i++)for(int j=0;j<2*n;j++)A[i][j]=j==n+i;for(int i=0;i<n;i++){A[i][i]=adj[i].size();for(int j:adj[i])if(j<n)A[i][j]=Q-1;}
  ll tau=1;for(int i=0;i<n;i++){int q=i;while(!A[q][i])q++;if(q!=i){tau=Q-tau;for(int j=0;j<2*n;j++)swap(A[q][j],A[i][j]);}tau=tau*A[i][i]%Q;ll g=inv(A[i][i],Q);for(int j=i;j<2*n;j++)A[i][j]=A[i][j]*g%Q;for(int r=0;r<n;r++)if(r!=i&&A[r][i]){ll h=Q-A[r][i];for(int j=i;j<2*n;j++)A[r][j]=(A[r][j]+h*A[i][j])%Q;}}
  static ll J[32][32];for(int i=0;i<nv;i++)for(int j=0;j<nv;j++)J[i][j]=i<n&&j<n?A[i][n+j]*tau%Q:0; // number of forests; exact
  auto go=[&](char cs,int e,const V&y){int k=nonzero(y)-(e>=0);if(k>(e<0?KA:KB)||k>=ne||(e>=0&&y[eu[e]]==y[ew[e]]))return;if(!f){faces();f=true;}tag=min(p,29);if(p>bigp)bigp=p;test(cs,k,e,y);};
  vector<ll> D(ne);for(int e=0;e<ne;e++){int s=eu[e],t=ew[e];D[e]=tau-2*(J[s][s]+J[t][t]-J[s][t]-J[t][s]);}
  auto lap=[&](int bd){Mt L(n,V(nv,0));for(int e=0;e<ne;e++){int a=eu[e],b=ew[e];ll w=e==bd?p-1:1;if(a<n){L[a][a]+=w;L[a][b]-=w;}if(b<n){L[b][b]+=w;L[b][a]-=w;}}for(auto&r:L){r[nv-1]=0;for(auto&x:r)x=mod(x,p);}Mt K=kernel(L,nv,p);Mt out;for(auto&z:K)if(!z[nv-1])out.push_back(z);return out;};
  for(int q:primes(tau)){p=q;singular++;span(lap(-1),[&](const V&y){go('A',-1,y);});for(int e=0;e<ne;e++)if(D[e]%p==0)span(lap(e),[&](const V&y){go('B',e,y);});}
  for(int e=0;e<ne;e++){int s=eu[e],t=ew[e];V z(nv);for(int i=0;i<nv;i++)z[i]=J[i][s]-J[i][t];vector<int> P;
   // D = 0: conductance 1 with all edges alike. If few edges are nonzero for almost all p, the others carry nothing, so the k squares alone
   // have conductance 1 and fill the board; excluded, since a perfect squared square has at least 21 tiles. The other primes are tested, and 5 and 7 always (to compare with graphtest).
   if(D[e])P=primes(D[e]);else{zeroD++;set<int> S={5,7};for(int g=0;g<ne;g++)if(ll d=z[ew[g]]-z[eu[g]])for(int q:primes(d))S.insert(q);P.assign(S.begin(),S.end());if(nonzero(z)-1<=KB){generic++;}}
   for(int q:P)if(tau%q){p=q;V y(nv);for(int i=0;i<nv;i++)y[i]=mod(z[i],p);go('B',e,y);}}
 }
 p=0;report();printf("boards with D=0: %lld, of these with at most KB nonzero edges for almost all p (excluded by the order): %lld; largest prime tested %lld\n",zeroD,generic,bigp);}
