// Exhaustive necessary conditions for exactly k tiles not divisible by m, for ONE fixed modulus m, residues n of the
// board (W=H=n mod m; for n != 0 the board is a square, W=H).   usage: twoaxis m k n [-v] Independent of levels.py /
// lev5.py: first the multigraph on the residue classes, then the split of every class into heights, then the other
// axis.
//  1 class multigraph: k edges on pairs of classes; integer flow with the class laws and sigma = s (mod m) exists; no
//  two sides forced equal 2 heights: partition the Ends in every class into blocks (heights), law at a height mod m in
//  every block, heights/sides generically different
//    (class laws over Q, tested in a random point mod a 31-bit prime: errs only towards killing with probability < 1e-6
//    per graph, recheck on survivors only)
//  3 corner law at every height: x class a_e for every tile;   4 x multigraph passes 1;  5 both class laws together:
//  lift and different sides. 6 heights on the other axis too: corner law there, sigma = height difference on both axes,
//  class laws, lift, all heights and sides different.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;
static const ull Q = 2147483647ULL;
int m, k, n0, B; // B=1 if board edge present (index k)
static ull pw(ull b, ull e) {
  ull r = 1;
  for (b %= Q; e; e >>= 1, b = b * b % Q)
    if (e & 1) r = r * b % Q;
  return r;
}
struct Edge {
  int a, b, s, w;
}; // classes a->b, s=b-a mod m
vector<Edge> ed;
mt19937_64 rng(7);
ll c_multi = 0, c_lift = 0, c_split = 0, c_level = 0, c_corner = 0, c_x = 0, c_joint = 0, c_graph = 0;
// random point of the solution space of rows*z=0 mod Q ; returns 2 points
static bool rnd(vector<vector<ll>> R, int N, vector<array<ull, 2>> &out) {
  int M = R.size();
  vector<vector<ull>> A(M, vector<ull>(N));
  for (int i = 0; i < M; i++)
    for (int j = 0; j < N; j++) A[i][j] = (R[i][j] % (ll)Q + Q) % Q;
  vector<int> pc;
  vector<char> isp(N, 0);
  int r = 0;
  for (int c = 0; c < N && r < M; c++) {
    int q = r;
    while (q < M && !A[q][c]) q++;
    if (q == M) continue;
    swap(A[q], A[r]);
    ull iv = pw(A[r][c], Q - 2);
    for (int j = c; j < N; j++) A[r][j] = A[r][j] * iv % Q;
    for (int i = 0; i < M; i++)
      if (i != r && A[i][c]) {
        ull g = Q - A[i][c];
        for (int j = c; j < N; j++) A[i][j] = (A[i][j] + g * A[r][j]) % Q;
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
static bool diffsides(const vector<array<ull, 2>> &z,
                      int cnt) { // first cnt entries nonzero and pairwise different up to sign
  for (int i = 0; i < cnt; i++) {
    if (!z[i][0] && !z[i][1]) return false;
    for (int j = 0; j < i; j++) {
      if (z[i] == z[j]) return false;
      if ((z[i][0] + z[j][0]) % Q == 0 && (z[i][1] + z[j][1]) % Q == 0) return false;
    }
  }
  return true;
}
// integer solution of R z = c ?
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
// class law rows in sigma (one per class): sum w_e sigma_e ([b=c]-[a=c]) = 0, for class labels given per edge
static vector<vector<ll>> flow(const vector<int> &a, const vector<int> &b) {
  int K = k + B;
  vector<vector<ll>> R(m, vector<ll>(K, 0));
  for (int e = 0; e < K; e++) {
    int w = e == k ? -1 : 1;
    R[b[e]][e] += w;
    R[a[e]][e] -= w;
  }
  return R;
}
static bool liftok(const vector<vector<ll>> &R, const vector<int> &s) {
  vector<ll> c(R.size());
  for (size_t i = 0; i < R.size(); i++) {
    ll q = 0;
    for (size_t e = 0; e < s.size(); e++) q += R[i][e] * s[e];
    if (q % m) return false;
    c[i] = -q / m;
  }
  return isolv(R, c, s.size());
}
// n != 0: sum of squares of the nonmultiples >= n^2/C, C = conductance of the class multigraph between 0 and n; so C >
// 1 is necessary
static bool condok(const vector<int> &a, const vector<int> &b) {
  if (!B) return true;
  vector<vector<double>> L(m, vector<double>(m + 1, 0));
  for (int e = 0; e < k; e++) {
    L[a[e]][a[e]]++;
    L[b[e]][b[e]]++;
    L[a[e]][b[e]]--;
    L[b[e]][a[e]]--;
  }
  // potential 0 at class 0, 1 at class n0; solve the others (components without poles are left at 0)
  vector<double> v(m, 0);
  v[n0] = 1;
  for (int it = 0; it < 200000; it++) {
    double ch = 0;
    for (int c = 0; c < m; c++)
      if (c != 0 && c != n0 && L[c][c] > 0) {
        double q = 0;
        for (int d = 0; d < m; d++)
          if (d != c) q -= L[c][d] * v[d];
        q /= L[c][c];
        ch = max(ch, fabs(q - v[c]));
        v[c] = q;
      }
    if (ch < 1e-14) break;
  }
  double C = 0;
  for (int d = 0; d < m; d++)
    if (d != 0) C -= L[0][d] * v[d];
  return C > 1 + 1e-7;
}
static bool classok(const vector<int> &a, const vector<int> &b, const vector<int> &s) {
  auto R = flow(a, b);
  if (!condok(a, b) || !liftok(R, s)) return false;
  vector<array<ull, 2>> z;
  if (!rnd(R, k + B, z)) return false;
  return diffsides(z, k);
}
set<vector<int>> good;
int phase = 1;
bool haslevel; // multigraphs (counts per pair, all symmetric images) that have at least one level graph
static bool allowed(const vector<int> &a, const vector<int> &b);
bool verbose = false;
bool primitive_ok() {
  int g = m;
  for (int e = 0; e < k; e++) g = __gcd(g, ed[e].s);
  return g == 1;
}
// ---- heights
vector<vector<pair<int, int>>> Ends; // per class: (edge, sign) sign=+1 if class is b
vector<vector<vector<int>>> parts;   // per class: list of block labels per end
vector<int> ha, hb;
int nh;
set<vector<int>> seenlevel;
static void corner();
static void level() {
  c_split++;
  int K = k + B;
  for (int e = 0; e < k; e++)
    for (int f = 0; f < e; f++)
      if ((ha[e] == ha[f] && hb[e] == hb[f]) || (ha[e] == hb[f] && hb[e] == ha[f])) return;
  // variables: heights; class laws
  vector<vector<ll>> R(m, vector<ll>(nh, 0));
  for (int e = 0; e < K; e++) {
    int w = e == k ? -1 : 1;
    R[ed[e].b][hb[e]] += w;
    R[ed[e].b][ha[e]] -= w;
    R[ed[e].a][ha[e]] += w;
    R[ed[e].a][hb[e]] -= w;
  }
  vector<array<ull, 2>> z;
  if (!rnd(R, nh, z)) return;
  for (int i = 0; i < nh; i++)
    for (int j = 0; j < i; j++)
      if (z[i] == z[j]) return;
  vector<array<ull, 2>> d(k);
  for (int e = 0; e < k; e++)
    for (int t = 0; t < 2; t++) d[e][t] = (z[hb[e]][t] + Q - z[ha[e]][t]) % Q;
  if (!diffsides(d, k)) return;
  // dedupe: relabel blocks canonically over permutations of parallel edges is costly; use sorted signature of heights
  // by first edge
  {
    map<int, int> r;
    vector<array<int, 2>> v; // canonical form up to exchanging parallel edges: iterate refinement of height labels
    vector<ull> h(nh, 0);
    vector<int> cl(nh);
    for (int e = 0; e < K; e++) {
      cl[ha[e]] = ed[e].a;
      cl[hb[e]] = ed[e].b;
    }
    for (int i = 0; i < nh; i++) h[i] = cl[i] * 1000003ULL + 7;
    for (int it = 0; it < 8; it++) {
      vector<ull> g(nh, 0);
      for (int e = 0; e < K; e++) {
        ull w = e == k ? 911 : 1;
        auto mix = [&](ull x) {
          x ^= x >> 31;
          x *= 0x9E3779B97F4A7C15ULL + w * 2;
          x ^= x >> 29;
          x *= 0xBF58476D1CE4E5B9ULL;
          return x ^ (x >> 32);
        };
        g[ha[e]] += mix(h[hb[e]]);
        g[hb[e]] += mix(h[ha[e]]);
      }
      for (int i = 0; i < nh; i++) h[i] = h[i] * 0x94D049BB133111EBULL + g[i];
    }
    vector<ull> hs(h);
    sort(hs.begin(), hs.end());
    bool uniq = true;
    for (int i = 1; i < nh; i++)
      if (hs[i] == hs[i - 1]) uniq = false;
    if (uniq) {
      vector<int> sig;
      for (int e = 0; e < K; e++) {
        int x = lower_bound(hs.begin(), hs.end(), h[ha[e]]) - hs.begin(),
            y = lower_bound(hs.begin(), hs.end(), h[hb[e]]) - hs.begin();
        sig.push_back(ed[e].a * 10000000 + ed[e].b * 100000 + x * 100 + y + (e == k ? 1000000000 : 0));
      }
      sort(sig.begin(), sig.end());
      for (ull q : hs) {
        sig.push_back((int)(q >> 33));
        sig.push_back((int)(q & 0x7fffffff));
      }
      if (!seenlevel.insert(sig).second) return;
    }
  }
  c_level++;
  haslevel = true;
  if (phase == 2) corner();
}
static void splitrec(int c) {
  if (c == m) {
    level();
    return;
  }
  if (Ends[c].empty()) {
    splitrec(c + 1);
    return;
  }
  int base = nh;
  for (auto &p : parts[c]) {
    int mx = 0;
    for (size_t i = 0; i < p.size(); i++) {
      mx = max(mx, p[i] + 1);
      if (Ends[c][i].second > 0)
        hb[Ends[c][i].first] = base + p[i];
      else
        ha[Ends[c][i].first] = base + p[i];
    }
    nh = base + mx;
    splitrec(c + 1);
  }
  nh = base;
}
static void partrec(int c, size_t i, vector<int> &p, vector<int> &sum, vector<int> &sz) {
  if (i == Ends[c].size()) {
    for (size_t j = 0; j < sum.size(); j++)
      if (sum[j] % m || sz[j] < 2) return;
    parts[c].push_back(p);
    return;
  }
  int e = Ends[c][i].first, v = Ends[c][i].second * ed[e].s * (e == k ? -1 : 1);
  v = ((v % m) + m) % m;
  int need = 0;
  for (int q : sz)
    if (q < 2) need++;
  if (need > (int)(Ends[c].size() - i)) return;
  // the Ends of parallel edges are interchangeable in the first class met: keep block labels nondecreasing there
  size_t lo = 0;
  if (i > 0) {
    int f = Ends[c][i - 1].first;
    if (f < k && e < k && ed[f].a == ed[e].a && ed[f].b == ed[e].b && ed[e].a == c) lo = p[i - 1];
  }
  for (size_t j = lo; j <= sum.size(); j++) {
    bool nw = j == sum.size();
    if (nw) {
      sum.push_back(0);
      sz.push_back(0);
    }
    sum[j] += v;
    sz[j]++;
    p.push_back(j);
    partrec(c, i + 1, p, sum, sz);
    p.pop_back();
    sum[j] -= v;
    sz[j]--;
    if (nw) {
      sum.pop_back();
      sz.pop_back();
    }
  }
}
// ---- corner law
vector<int> xa;
vector<vector<int>> hedges;
vector<int> order_;
ll nodes;
bool hit;
ll c_full = 0, c_fgraph = 0;
bool fhit;
static bool full(bool all) { // split the x classes into x heights; true if a consistent pair of level structures exists
  int K = k + B;
  vector<int> a(K), b(K);
  for (int e = 0; e < K; e++) {
    a[e] = xa[e];
    b[e] = (xa[e] + ed[e].s) % m;
  }
  vector<vector<pair<int, int>>> en(m);
  for (int e = 0; e < K; e++) {
    en[a[e]].push_back({e, -1});
    en[b[e]].push_back({e, 1});
  }
  vector<vector<vector<int>>> ps(m);
  for (int c = 0; c < m; c++) {
    vector<int> p;
    vector<vector<int>> sum;
    function<void(size_t)> rec = [&](size_t i) {
      int need = 0;
      for (auto &q : sum)
        for (int z : q) need += abs(z);
      if (need > 2 * (int)(en[c].size() - i)) return;
      if (i == en[c].size()) {
        ps[c].push_back(p);
        return;
      }
      int e = en[c][i].first, w = en[c][i].second * (e == k ? -1 : 1);
      for (size_t j = 0; j <= sum.size(); j++) {
        bool nw = j == sum.size();
        if (nw) sum.push_back(vector<int>(m, 0));
        sum[j][ed[e].b] += w;
        sum[j][ed[e].a] -= w;
        p.push_back(j);
        rec(i + 1);
        p.pop_back();
        sum[j][ed[e].b] -= w;
        sum[j][ed[e].a] += w;
        if (nw) sum.pop_back();
      }
    };
    rec(0);
    if (ps[c].empty()) return false;
  }
  vector<int> xh(K), xb(K);
  int nx = 0;
  bool found = false;
  vector<int> xr;
  function<void(int)> go = [&](int c) {
    if (found && !all) return;
    if (c < m) {
      if (en[c].empty()) {
        go(c + 1);
        return;
      }
      int base = nx;
      for (auto &p : ps[c]) {
        int mx = 0;
        for (size_t i = 0; i < p.size(); i++) {
          mx = max(mx, p[i] + 1);
          (en[c][i].second > 0 ? xb : xh)[en[c][i].first] = base + p[i];
        }
        nx = base + mx;
        go(c + 1);
      }
      nx = base;
      return;
    }
    for (int e = 0; e < k; e++)
      for (int f = 0; f < e; f++) {
        if (xh[e] == xh[f] && xb[e] == xb[f]) return;
        if (xh[e] == xb[f] && xb[e] == xh[f]) return;
      }
    int N = nh + nx;
    vector<vector<ll>> R;
    for (int e = 0; e < K; e++) {
      vector<ll> r(N, 0);
      r[hb[e]]++;
      r[ha[e]]--;
      r[nh + xb[e]]--;
      r[nh + xh[e]]++;
      R.push_back(r);
    }
    for (int ax = 0; ax < 2; ax++)
      for (int c = 0; c < m; c++) {
        vector<ll> r(N, 0);
        for (int e = 0; e < K; e++) {
          int p = ax ? a[e] : ed[e].a, q = ax ? b[e] : ed[e].b;
          int w = (e == k ? -1 : 1) * ((q == c) - (p == c));
          r[hb[e]] += w;
          r[ha[e]] -= w;
        }
        R.push_back(r);
      }
    vector<array<ull, 2>> z;
    if (!rnd(R, N, z)) return;
    for (int i = 0; i < nh; i++)
      for (int j = 0; j < i; j++)
        if (z[i] == z[j]) return;
    for (int i = nh; i < N; i++)
      for (int j = nh; j < i; j++)
        if (z[i] == z[j]) return;
    vector<array<ull, 2>> d(k);
    for (int e = 0; e < k; e++)
      for (int t = 0; t < 2; t++) d[e][t] = (z[hb[e]][t] + Q - z[ha[e]][t]) % Q;
    if (!diffsides(d, k)) return;
    vector<int> rho(N);
    for (int e = 0; e < K; e++) {
      rho[ha[e]] = ed[e].a;
      rho[hb[e]] = ed[e].b;
      rho[nh + xh[e]] = a[e];
      rho[nh + xb[e]] = b[e];
    }
    vector<ll> cc(R.size());
    for (size_t i = 0; i < R.size(); i++) {
      ll q = 0;
      for (int j = 0; j < N; j++) q += R[i][j] * rho[j];
      if (q % m) return;
      cc[i] = -q / m;
    }
    if (!isolv(R, cc, N)) return;
    found = true;
    if (all) {
      c_full++;
      if (verbose) {
        printf("F");
        for (int e = 0; e < K; e++)
          printf(" %d>%d:%d>%d:%d>%d:%d>%d", ha[e], hb[e], ed[e].a, ed[e].b, xh[e], xb[e], a[e], b[e]);
        puts("");
      }
    }
  };
  go(0);
  return found;
}
static void joint() {
  c_corner++;
  int K = k + B;
  vector<int> a(K), b(K);
  for (int e = 0; e < K; e++) {
    a[e] = xa[e];
    b[e] = (xa[e] + ed[e].s) % m;
  }
  if (!allowed(a, b)) return;
  c_x++;
  // variables heights nh ; sigma_e = h_b-h_a ; y class laws, x class laws
  vector<vector<ll>> R;
  auto add = [&](const vector<int> &p, const vector<int> &q) {
    for (int c = 0; c < m; c++) {
      vector<ll> r(nh, 0);
      for (int e = 0; e < K; e++) {
        int w = (e == k ? -1 : 1) * ((q[e] == c) - (p[e] == c));
        r[hb[e]] += w;
        r[ha[e]] -= w;
      }
      R.push_back(r);
    }
  };
  vector<int> ya(K), yb(K);
  for (int e = 0; e < K; e++) {
    ya[e] = ed[e].a;
    yb[e] = ed[e].b;
  }
  add(ya, yb);
  add(a, b);
  vector<array<ull, 2>> z;
  if (!rnd(R, nh, z)) return;
  vector<array<ull, 2>> d(k);
  for (int e = 0; e < k; e++)
    for (int t = 0; t < 2; t++) d[e][t] = (z[hb[e]][t] + Q - z[ha[e]][t]) % Q;
  if (!diffsides(d, k)) return;
  vector<ll> c(R.size());
  vector<int> rho(nh);
  for (int e = 0; e < K; e++) {
    rho[ha[e]] = ed[e].a;
    rho[hb[e]] = ed[e].b;
  }
  for (size_t i = 0; i < R.size(); i++) {
    ll q = 0;
    for (int j = 0; j < nh; j++) q += R[i][j] * rho[j];
    if (q % m) return;
    c[i] = -q / m;
  }
  if (!isolv(R, c, nh)) return;
  c_joint++;
  hit = true;
  if (full(true)) fhit = true;
}
static void crec(size_t oi) {
  nodes++;
  if (oi == order_.size()) {
    joint();
    return;
  }
  int h = order_[oi];
  vector<int> fr;
  int sum[64] = {0};
  for (int e : hedges[h]) {
    if (xa[e] < 0)
      fr.push_back(e);
    else {
      int w = (hb[e] == h ? 1 : -1) * (e == k ? -1 : 1);
      sum[(xa[e] + ed[e].s) % m] += w;
      sum[xa[e]] -= w;
    }
  }
  function<void(size_t)> go = [&](size_t i) {
    if (i == fr.size()) {
      for (int c = 0; c < m; c++)
        if (sum[c]) return;
      crec(oi + 1);
      return;
    }
    int rest = 0;
    for (int c = 0; c < m; c++) rest += abs(sum[c]);
    if (rest > 2 * (int)(fr.size() - i)) return;
    int e = fr[i], w = (hb[e] == h ? 1 : -1);
    for (int a = 0; a < m; a++) {
      xa[e] = a;
      sum[(a + ed[e].s) % m] += w;
      sum[a] -= w;
      go(i + 1);
      sum[(a + ed[e].s) % m] -= w;
      sum[a] += w;
      if (!B && oi == 0 && i == 0 && fr.size() == hedges[h].size()) break;
    }
    xa[e] = -1;
  };
  go(0);
}
static void corner() {
  int K = k + B;
  hedges.assign(nh, {});
  for (int e = 0; e < K; e++) {
    hedges[ha[e]].push_back(e);
    hedges[hb[e]].push_back(e);
  } // order: most determined first
  xa.assign(K, -1);
  if (B) xa[k] = 0;
  vector<char> done(nh, 0), kn(K, 0);
  if (B) kn[k] = 1;
  order_.clear();
  for (int i = 0; i < nh; i++) {
    int bh = -1, bv = 99;
    for (int h = 0; h < nh; h++)
      if (!done[h]) {
        int u = 0;
        for (int e : hedges[h]) u += !kn[e];
        if (u < bv) {
          bv = u;
          bh = h;
        }
      }
    done[bh] = 1;
    order_.push_back(bh);
    for (int e : hedges[bh]) kn[e] = 1;
  }
  hit = fhit = false;
  crec(0);
  if (hit) c_graph++;
  if (fhit) c_fgraph++;
}
// ---- multigraphs
vector<array<int, 2>> pr;
vector<int> cnt;
vector<vector<int>> sym;
static bool allowed(const vector<int> &a, const vector<int> &b) {
  vector<int> key(pr.size(), 0);
  static map<array<int, 2>, int> ix;
  if (ix.empty())
    for (size_t i = 0; i < pr.size(); i++) ix[pr[i]] = i;
  for (int e = 0; e < k; e++) key[ix[{min(a[e], b[e]), max(a[e], b[e])}]]++;
  return good.count(key);
}
static void multi() {   // canonical under symmetries of the classes
  for (auto &g : sym) { // compare cnt with its image
    static vector<int> im;
    im.assign(pr.size(), 0);
    for (size_t i = 0; i < pr.size(); i++) im[g[i]] = cnt[i];
    if (im < cnt) return;
  }
  c_multi++;
  if (phase == 2 && !good.count(cnt)) return;
  ed.clear();
  for (size_t i = 0; i < pr.size(); i++)
    for (int t = 0; t < cnt[i]; t++) ed.push_back({pr[i][0], pr[i][1], pr[i][1] - pr[i][0], 1});
  if (!primitive_ok()) return;
  ll ar = 0;
  for (auto &e : ed) ar += e.s * e.s;
  if ((ar - n0 * n0) % m) return;
  if (B) ed.push_back({0, n0, n0, -1});
  vector<int> a, b, s;
  for (auto &e : ed) {
    a.push_back(e.a);
    b.push_back(e.b);
    s.push_back(e.s);
  }
  if (!classok(a, b, s)) return;
  c_lift++;
  Ends.assign(m, {});
  for (int e = 0; e < k + B; e++) {
    Ends[ed[e].a].push_back({e, -1});
    Ends[ed[e].b].push_back({e, 1});
  }
  parts.assign(m, {});
  for (int c = 0; c < m; c++) {
    vector<int> p, u, v;
    partrec(c, 0, p, u, v);
    if (!Ends[c].empty() && parts[c].empty()) return;
  }
  ha.assign(k + B, 0);
  hb.assign(k + B, 0);
  nh = 0;
  seenlevel.clear();
  haslevel = false;
  splitrec(0);
  if (phase == 1 && haslevel) {
    good.insert(cnt);
    for (auto &g : sym) {
      vector<int> im(pr.size());
      for (size_t i = 0; i < pr.size(); i++) im[g[i]] = cnt[i];
      good.insert(im);
    }
  }
}
static void mrec(size_t i, int left) {
  if (i + 1 == pr.size()) {
    cnt[i] = left;
    multi();
    return;
  }
  for (int c = 0; c <= left; c++) {
    cnt[i] = c;
    mrec(i + 1, left - c);
  }
  cnt[i] = 0;
}
int main(int A, char **v) {
  m = atoi(v[1]);
  k = atoi(v[2]);
  n0 = atoi(v[3]);
  B = n0 ? 1 : 0;
  verbose = !strcmp(v[A - 1], "-v");
  for (int a = 0; a < m; a++)
    for (int b = a + 1; b < m; b++) pr.push_back({a, b});
  cnt.assign(pr.size(), 0);
  map<array<int, 2>, int> ix;
  for (size_t i = 0; i < pr.size(); i++) ix[pr[i]] = i;
  for (int u = 1; u < m; u++)
    if (__gcd(u, m) == 1)
      for (int t = 0; t < m; t++) {
        if (n0) { // the pair (0,n0) must be kept; n0 is a fixed representative
          int x = t, y = (u * n0 + t) % m;
          if (!((x == 0 && y == n0) || (x == n0 && y == 0))) continue;
        }
        if (u == 1 && t == 0) continue;
        vector<int> g(pr.size());
        for (size_t i = 0; i < pr.size(); i++) {
          int a = (u * pr[i][0] + t) % m, b = (u * pr[i][1] + t) % m;
          g[i] = ix[{min(a, b), max(a, b)}];
        }
        sym.push_back(g);
      }
  mrec(0, k);
  ll cm = c_multi, cl = c_lift;
  int gm = 0;
  {
    set<vector<int>> t;
    for (auto &x : good) {
      vector<int> b = x;
      for (auto &g : sym) {
        vector<int> im(pr.size());
        for (size_t i = 0; i < pr.size(); i++) im[g[i]] = x[i];
        b = min(b, im);
      }
      t.insert(b);
    }
    gm = t.size();
  }
  c_split = c_level = 0;
  phase = 2;
  if (gm) mrec(0, k);
  c_multi = cm;
  c_lift = cl;
  printf("m=%d k=%d n=%d: multigraphs %lld, class laws+lift %lld, with level graphs %d, splits %lld, level graphs "
         "%lld, corner solutions %lld, x multigraph ok %lld, joint %lld on %lld level graphs, both axes split %lld on "
         "%lld level graphs\n",
         m, k, n0, c_multi, c_lift, gm, c_split, c_level, c_corner, c_x, c_joint, c_graph, c_full, c_fgraph);
}
