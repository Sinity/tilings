// All primes p>=5 at once, one axis: class multigraphs first. usage: allprimes k mode   mode 0: p | W,H ; mode 1:
// square, p does not divide n. Shares no search code with lev5.py: connected loopless multigraphs with k edges, every
// class with >= 3 ends (board end counted), up to isomorphism; mode 1: every choice of the pair of classes {0,n}.
// Laplacian (board weight -1): D = tau(T)-tau(T/st) (mode 0: tau(T)). Residues exist only for p | D, or D=0. D<=0 in
// mode 1 is conductance C=tau(T)/tau(T/st)<=1, excluded by Cauchy-Schwarz and the area (for every p). So only primes
// dividing D>0 remain; for each:
//  all residue vectors (kernel mod p, all classes different), lift to integers + sides different, split into heights
//  with the law mod p, class laws over Q.
// Disconnected multigraphs: a component without the board would be a mode 0 solution with fewer edges; run mode 0 for
// smaller k first.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;
static const ull Q = 2147483647ULL;
typedef vector<signed char> G; // c*c multiplicities, first entry c
int k, mode;
static G canon(const G &g) {
  int c = g[0];
  auto M = [&](int i, int j) { return (int)g[1 + i * c + j]; };
  G best;
  function<void(vector<int>)> rec = [&](vector<int> col) { // refine
    while (1) {
      vector<pair<vector<int>, int>> s(c);
      for (int i = 0; i < c; i++) {
        vector<int> v;
        for (int j = 0; j < c; j++)
          if (j != i) v.push_back(col[j] * 32 + M(i, j));
        sort(v.begin(), v.end());
        v.insert(v.begin(), col[i]);
        s[i] = {v, i};
      }
      sort(s.begin(), s.end());
      vector<int> n(c);
      int q = 0;
      for (int i = 0; i < c; i++) {
        if (i && s[i].first != s[i - 1].first) q = i;
        n[s[i].second] = q;
      }
      if (n == col) break;
      col = n;
    }
    vector<int> cnt(c, 0);
    for (int x : col) cnt[x]++;
    int cell = -1;
    for (int i = 0; i < c; i++)
      if (cnt[i] > 1) {
        cell = i;
        break;
      }
    if (cell < 0) {
      G h(1 + c * c);
      h[0] = c;
      for (int i = 0; i < c; i++)
        for (int j = 0; j < c; j++) h[1 + col[i] * c + col[j]] = M(i, j);
      if (best.empty() || h > best) best = h;
      return;
    }
    for (int i = 0; i < c; i++)
      if (col[i] == cell) {
        auto n = col;
        for (int j = 0; j < c; j++)
          if (col[j] == cell && j != i) n[j] = cell + 1;
        rec(n);
      }
  };
  rec(vector<int>(c, 0));
  return best;
}
static ll det(vector<vector<ll>> A) {
  int n = A.size();
  ll pr = 1, sg = 1;
  for (int i = 0; i < n; i++) {
    int p = i;
    while (p < n && !A[p][i]) p++;
    if (p == n) return 0;
    if (p != i) {
      swap(A[p], A[i]);
      sg = -sg;
    }
    for (int r = i + 1; r < n; r++)
      for (int j = i + 1; j < n; j++) A[r][j] = (ll)(((__int128)A[r][j] * A[i][i] - (__int128)A[r][i] * A[i][j]) / pr);
    pr = A[i][i];
  }
  return n ? sg * A[n - 1][n - 1] : 1;
}
static ll md(ll a, ll p) {
  a %= p;
  return a < 0 ? a + p : a;
}
static ll pw(ll b, ll e, ll p) {
  ll r = 1;
  b = md(b, p);
  for (; e; e >>= 1, b = (__int128)b * b % p)
    if (e & 1) r = (__int128)r * b % p;
  return r;
}
static mt19937_64 rng(11);
static bool rnd(const vector<vector<ll>> &R, int N, vector<array<ull, 2>> &out) {
  int M = R.size();
  vector<vector<ull>> A(M, vector<ull>(N));
  for (int i = 0; i < M; i++)
    for (int j = 0; j < N; j++) A[i][j] = md(R[i][j], Q);
  vector<int> pc;
  vector<char> isp(N, 0);
  int r = 0;
  for (int c = 0; c < N && r < M; c++) {
    int q = r;
    while (q < M && !A[q][c]) q++;
    if (q == M) continue;
    swap(A[q], A[r]);
    ull iv = pw(A[r][c], Q - 2, Q);
    for (auto &x : A[r]) x = x * iv % Q;
    for (int i = 0; i < M; i++)
      if (i != r && A[i][c]) {
        ull g = Q - A[i][c];
        for (int j = 0; j < N; j++) A[i][j] = (A[i][j] + g * A[r][j]) % Q;
      }
    pc.push_back(c);
    isp[c] = 1;
    r++;
  }
  out.assign(N, {0, 0});
  if (r == N) return false;
  for (int t = 0; t < 2; t++) {
    for (int c = 0; c < N; c++)
      if (!isp[c]) out[c][t] = rng() % Q;
    for (int i = 0; i < r; i++) {
      ull s = 0;
      for (int c = 0; c < N; c++)
        if (!isp[c]) s = (s + A[i][c] * out[c][t]) % Q;
      out[pc[i]][t] = (Q - s) % Q;
    }
  }
  return true;
}
static bool diffs(const vector<array<ull, 2>> &z, int n) {
  for (int i = 0; i < n; i++) {
    if (!z[i][0] && !z[i][1]) return false;
    for (int j = 0; j < i; j++) {
      if (z[i] == z[j]) return false;
      if ((z[i][0] + z[j][0]) % Q == 0 && (z[i][1] + z[j][1]) % Q == 0) return false;
    }
  }
  return true;
}
static bool isolv(vector<vector<ll>> A, vector<ll> c, int N) {
  int M = A.size(), col = 0;
  vector<pair<int, int>> pv;
  for (int r = 0; r < M; r++) {
    while (1) {
      int cnt = 0, j0 = -1;
      for (int j = col; j < N; j++)
        if (A[r][j]) {
          cnt++;
          if (j0 < 0 || llabs(A[r][j]) < llabs(A[r][j0])) j0 = j;
        }
      if (cnt <= 1) {
        if (cnt) {
          if (j0 != col)
            for (int i = 0; i < M; i++) swap(A[i][j0], A[i][col]);
          pv.push_back({r, col++});
        }
        break;
      }
      for (int j = col; j < N; j++)
        if (j != j0 && A[r][j]) {
          ll q = A[r][j] / A[r][j0];
          for (int i = 0; i < M; i++) A[i][j] -= q * A[i][j0];
        }
    }
  }
  size_t q = 0;
  for (int r = 0; r < M; r++) {
    if (q < pv.size() && pv[q].first == r) {
      int j = pv[q].second;
      if (c[r] % A[r][j]) return false;
      ll w = c[r] / A[r][j];
      for (int i = 0; i < M; i++) c[i] -= A[i][j] * w;
      q++;
    } else if (c[r])
      return false;
  }
  return true;
}
struct Ed {
  int a, b, w;
};
ll cG = 0, cPair = 0, cC1 = 0, cPrimeCases = 0, cRho = 0, cLift = 0;
map<ll, array<ll, 4>> byp; // per prime: residue vectors, lifted, with level graph, level graphs
static ll splits(const vector<Ed> &E, const vector<ll> &rho, int c, ll p, bool pr) {
  int K = E.size();
  vector<vector<pair<int, int>>> en(c);
  for (int e = 0; e < K; e++) {
    en[E[e].a].push_back({e, -1});
    en[E[e].b].push_back({e, 1});
  }
  vector<vector<vector<int>>> ps(c);
  for (int x = 0; x < c; x++) {
    vector<int> q;
    vector<ll> sum;
    vector<int> sz;
    function<void(size_t)> rec = [&](size_t i) {
      int need = 0;
      for (int s : sz) need += s < 2;
      if (need > (int)(en[x].size() - i)) return;
      if (i == en[x].size()) {
        for (size_t j = 0; j < sum.size(); j++)
          if (sum[j] % p || sz[j] < 2) return;
        ps[x].push_back(q);
        return;
      }
      int e = en[x][i].first;
      ll v = md((rho[E[e].b] - rho[E[e].a]) * en[x][i].second * E[e].w, p);
      size_t lo = 0;
      if (i) {
        int f = en[x][i - 1].first;
        if (E[f].w == 1 && E[e].w == 1 && E[f].a == E[e].a && E[f].b == E[e].b && E[e].a == x) lo = q[i - 1];
      }
      for (size_t j = lo; j <= sum.size(); j++) {
        bool nw = j == sum.size();
        if (nw) {
          sum.push_back(0);
          sz.push_back(0);
        }
        sum[j] += v;
        sz[j]++;
        q.push_back(j);
        rec(i + 1);
        q.pop_back();
        sum[j] -= v;
        sz[j]--;
        if (nw) {
          sum.pop_back();
          sz.pop_back();
        }
      }
    };
    rec(0);
    if (ps[x].empty()) return 0;
  }
  vector<int> ha(K), hb(K);
  int nh = 0;
  ll found = 0;
  function<void(int)> go = [&](int x) {
    if (x < c) {
      int base = nh;
      for (auto &q : ps[x]) {
        int mx = 0;
        for (size_t i = 0; i < q.size(); i++) {
          mx = max(mx, q[i] + 1);
          (en[x][i].second > 0 ? hb : ha)[en[x][i].first] = base + q[i];
        }
        nh = base + mx;
        go(x + 1);
      }
      nh = base;
      return;
    }
    for (int e = 0; e < k; e++)
      for (int f = 0; f < e; f++)
        if ((ha[e] == ha[f] && hb[e] == hb[f]) || (ha[e] == hb[f] && hb[e] == ha[f])) return;
    vector<vector<ll>> R(c, vector<ll>(nh, 0));
    for (int e = 0; e < K; e++) {
      int w = E[e].w;
      R[E[e].b][hb[e]] += w;
      R[E[e].b][ha[e]] -= w;
      R[E[e].a][ha[e]] += w;
      R[E[e].a][hb[e]] -= w;
    }
    vector<array<ull, 2>> z;
    if (!rnd(R, nh, z)) return;
    for (int i = 0; i < nh; i++)
      for (int j = 0; j < i; j++)
        if (z[i] == z[j]) return;
    vector<array<ull, 2>> d(k);
    for (int e = 0; e < k; e++)
      for (int t = 0; t < 2; t++) d[e][t] = (z[hb[e]][t] + Q - z[ha[e]][t]) % Q;
    if (!diffs(d, k)) return;
    found++;
    if (pr && found <= 3) {
      printf("LEVEL p=%lld k=%d mode %d:", p, k, mode);
      for (int e = 0; e < K; e++)
        printf(" %d>%d(%lld>%lld)%s", ha[e], hb[e], rho[E[e].a], rho[E[e].b], E[e].w < 0 ? "board" : "");
      puts("");
    }
  };
  go(0);
  return found;
}
static void primecase(const vector<Ed> &E, int c, int s, ll p) {
  cPrimeCases++; // kernel of L mod p with rho[s]=0
  vector<vector<ll>> A(c, vector<ll>(c, 0));
  for (auto &e : E) {
    A[e.a][e.a] += e.w;
    A[e.b][e.b] += e.w;
    A[e.a][e.b] -= e.w;
    A[e.b][e.a] -= e.w;
  }
  for (auto &r : A)
    for (auto &x : r) x = md(x, p);
  for (int i = 0; i < c; i++) A[i][s] = 0;
  vector<int> pc;
  vector<char> isp(c, 0);
  int r = 0;
  for (int x = 0; x < c && r < c; x++) {
    int q = r;
    while (q < c && !A[q][x]) q++;
    if (q == c) continue;
    swap(A[q], A[r]);
    ll iv = pw(A[r][x], p - 2, p);
    for (auto &y : A[r]) y = y * iv % p;
    for (int i = 0; i < c; i++)
      if (i != r && A[i][x]) {
        ll f = A[i][x];
        for (int j = 0; j < c; j++) A[i][j] = md(A[i][j] - f * A[r][j], p);
      }
    pc.push_back(x);
    isp[x] = 1;
    r++;
  }
  vector<int> fr;
  for (int x = 0; x < c; x++)
    if (!isp[x] && x != s) fr.push_back(x);
  if (fr.empty()) return;
  vector<ll> f(fr.size(), 0);
  function<void(size_t, bool)> rec = [&](size_t i, bool nz) {
    if (i == fr.size()) {
      if (!nz) return;
      vector<ll> rho(c, 0);
      for (size_t j = 0; j < fr.size(); j++) rho[fr[j]] = f[j];
      for (int q = 0; q < r; q++) {
        ll z = 0;
        for (size_t j = 0; j < fr.size(); j++) z = (z + A[q][fr[j]] * f[j]) % p;
        rho[pc[q]] = md(-z, p);
      }
      set<ll> S(rho.begin(), rho.end());
      if ((int)S.size() < c) return;
      cRho++;
      auto &B = byp[p];
      B[0]++;
      int K = E.size();
      vector<vector<ll>> R(c, vector<ll>(K, 0));
      vector<ll> cc(c, 0);
      for (int e = 0; e < K; e++) {
        R[E[e].b][e] += E[e].w;
        R[E[e].a][e] -= E[e].w;
      }
      for (int x = 0; x < c; x++) {
        ll q = 0;
        for (int e = 0; e < K; e++) q += R[x][e] * (rho[E[e].b] - rho[E[e].a]);
        if (q % p) {
          puts("BUG");
          exit(1);
        }
        cc[x] = -q / p;
      }
      if (!isolv(R, cc, K)) return;
      B[1]++;
      cLift++;
      ll n = splits(E, rho, c, p, true);
      if (n) {
        B[2]++;
        B[3] += n;
      }
      return;
    }
    for (ll a = 0; a < (nz ? p : 2); a++) {
      f[i] = a;
      rec(i + 1, nz || a);
    }
    f[i] = 0;
  };
  rec(0, false);
}
static void handle(const G &g) {
  int c = g[0];
  vector<int> dg(c, 0);
  vector<Ed> E;
  for (int i = 0; i < c; i++)
    for (int j = 0; j < c; j++) {
      dg[i] += g[1 + i * c + j];
      if (i < j)
        for (int q = 0; q < g[1 + i * c + j]; q++) E.push_back({i, j, 1});
    }
  // connected
  vector<int> st = {0};
  vector<char> vis(c, 0);
  vis[0] = 1;
  for (size_t i = 0; i < st.size(); i++)
    for (int j = 0; j < c; j++)
      if (g[1 + st[i] * c + j] && !vis[j]) {
        vis[j] = 1;
        st.push_back(j);
      }
  if ((int)st.size() < c) return;
  cG++;
  auto lap = [&](int s, int t) {
    vector<vector<ll>> A(c, vector<ll>(c, 0));
    for (auto &e : E) {
      A[e.a][e.a]++;
      A[e.b][e.b]++;
      A[e.a][e.b]--;
      A[e.b][e.a]--;
    }
    if (s >= 0) {
      A[s][s]--;
      A[t][t]--;
      A[s][t]++;
      A[t][s]++;
    }
    return A;
  };
  auto minor = [&](vector<vector<ll>> A, int s) {
    A.erase(A.begin() + s);
    for (auto &r : A) r.erase(r.begin() + s);
    return det(A);
  };
  // sides different at class level (independent of p)
  auto run = [&](int s, int t) {
    ll D = minor(lap(s, t), s < 0 ? 0 : s);
    vector<Ed> F = E;
    if (s >= 0) F.push_back({s, t, -1});
    if (D <= 0) {
      cC1++;
      return;
    }
    int K = F.size();
    vector<vector<ll>> R(c, vector<ll>(K, 0));
    for (int e = 0; e < K; e++) {
      R[F[e].b][e] += F[e].w;
      R[F[e].a][e] -= F[e].w;
    }
    vector<array<ull, 2>> z;
    if (!rnd(R, K, z) || !diffs(z, k)) return;
    while (D % 2 == 0) D /= 2;
    while (D % 3 == 0) D /= 3;
    for (ll p = 5; D > 1; p += 2) {
      if (p * p > D) p = D;
      if (D % p) continue;
      while (D % p == 0) D /= p;
      if (p >= c) primecase(F, c, s < 0 ? 0 : s, p);
    }
  };
  if (!mode) {
    for (int d : dg)
      if (d < 3) return;
    cPair++;
    run(-1, -1);
  } else
    for (int s = 0; s < c; s++)
      for (int t = s + 1; t < c; t++) {
        bool ok = true;
        for (int i = 0; i < c; i++)
          if (dg[i] + (i == s || i == t) < 3) ok = false;
        if (ok) {
          cPair++;
          run(s, t);
        }
      }
}
int main(int, char **v) {
  k = atoi(v[1]);
  mode = atoi(v[2]);
  int cm = (2 * k + 2 * mode) / 3;
  for (int c = 2; c <= cm; c++) {
    set<G> cur;
    G g0(1 + c * c, 0);
    g0[0] = c;
    cur.insert(g0);
    for (int e = 1; e <= k; e++) {
      set<G> nx;
      for (auto &g : cur)
        for (int i = 0; i < c; i++)
          for (int j = i + 1; j < c; j++) {
            G h = g;
            h[1 + i * c + j]++;
            h[1 + j * c + i]++;
            int def = 0;
            for (int x = 0; x < c; x++) {
              int d = 0;
              for (int y = 0; y < c; y++) d += h[1 + x * c + y];
              def += max(0, 3 - d);
            }
            if (def > 2 * (k - e) + 2 * mode) continue;
            nx.insert(canon(h));
          }
      cur.swap(nx);
    }
    fprintf(stderr, "k=%d mode %d classes %d: %zu multigraphs\n", k, mode, c, cur.size());
    for (auto &g : cur) handle(g);
  }
  printf("k=%d mode %d (%s): connected multigraphs %lld, with board pair %lld, conductance<=1 %lld, (graph,prime) "
         "cases %lld, residue vectors %lld, lifted %lld\n",
         k, mode, mode ? "square, p not | n" : "p | W,H", cG, cPair, cC1, cPrimeCases, cRho, cLift);
  ll mx = 0;
  for (auto &[p, b] : byp) mx = max(mx, p);
  printf("  largest prime with residues %lld; primes with a level graph:", mx);
  bool any = false;
  for (auto &[p, b] : byp)
    if (b[2]) {
      any = true;
      printf(" %lld (%lld graphs, %lld splits)", p, b[2], b[3]);
    }
  puts(any ? "" : " none");
}
