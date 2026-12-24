// Skeleton candidates. stdin: planar_code (simple plane graphs). args: P E KA KB   modulus m=P^E.
// Vertices = horizontal segments, faces = vertical segments, edges = tiles, one edge = the board.
// Case A (m | board): y in (Z/m)^V harmonic on the whole graph, >=1 edge with difference 0 (any of these may be the
// board). Case B (board side n not 0 mod m, W=H): harmonic with weight -1 on the board edge e, difference on e nonzero.
// Nonzero edges = nonmultiples, zero edges = rectangles with both sides divisible by m.
// Prints candidates with at most KA (KB) nonmultiples, histogram to stderr.
#include <bits/stdc++.h>
using namespace std;
int P, X, M, KA, KB;
int inv_[256], val_[256];
long long hA[64], hB[64], ng = 0;
static int adj[40][40], deg_[40], nv;
int eu[99], ew[99], E;
static int A[40][40];
static long long capped = 0, maxsol = 0; // capped must stay 0
static vector<array<int, 24>> sol;
// kernel of A (n x n) mod P^X, all elements up to cap; free coordinate last vertex fixed 0 (constants) by caller
static void kernel(int n) {
  static int B[40][40];
  int perm[40];
  for (int i = 0; i < n; i++) {
    perm[i] = i;
    memcpy(B[i], A[i], sizeof(int) * n);
  }
  int piv[40];
  int r = 0;
  for (; r < n; r++) {
    int bi = -1, bj = -1, bv = X;
    for (int i = r; i < n && bv; i++)
      for (int j = r; j < n; j++) {
        int v = val_[B[i][j]];
        if (v < bv) {
          bv = v;
          bi = i;
          bj = j;
          if (!v) break;
        }
      }
    if (bi < 0) break;
    if (bi != r) swap(B[bi], B[r]);
    if (bj != r) {
      for (int i = 0; i < n; i++) swap(B[i][bj], B[i][r]);
      swap(perm[bj], perm[r]);
    }
    int pw = 1;
    for (int t = 0; t < bv; t++) pw *= P;
    int u = inv_[(B[r][r] / pw) % M];                      // B[r][r]=pw*unit
    for (int j = r; j < n; j++) B[r][j] = B[r][j] * u % M; // now pivot = pw mod M
    for (int i = r + 1; i < n; i++)
      if (B[i][r]) {
        int f = B[i][r] / pw;
        for (int j = r; j < n; j++) B[i][j] = ((B[i][j] - f * B[r][j]) % M + M) % M;
      }
    piv[r] = pw;
  }
  sol.clear();
  // free: coordinates r..n-1 any; pivot rows give pw*(y_r + ...)=0 => y_r = -... + (M/pw)*t
  array<int, 24> y;
  y.fill(0);
  function<void(int)> rec = [&](int i) {
    if (sol.size() > 2000000) {
      capped++;
      return;
    }
    if (i < 0) {
      array<int, 24> z;
      z.fill(0);
      for (int j = 0; j < n; j++) z[perm[j]] = y[j];
      sol.push_back(z);
      return;
    }
    if (i >= r) {
      for (int a = 0; a < M; a++) {
        y[i] = a;
        rec(i - 1);
      }
      return;
    }
    int s = 0;
    for (int j = i + 1; j < n; j++) s += B[i][j] * y[j];
    s %= M;
    int pw = piv[i]; // pw*y+s=0 mod M ; s divisible by pw (row divisible)
    int b = ((-(s / pw)) % M + M) % M;
    int step = M / pw;
    for (int t = 0; t < pw; t++) {
      y[i] = (b + t * step) % M;
      rec(i - 1);
    }
  };
  rec(n - 1);
}
static void dump(char c, int k, int e, const array<int, 24> &y) {
  printf("%c %d %d |", c, k, e);
  for (int i = 0; i < nv; i++) printf(" %d", y[i]);
  printf(" |");
  for (int i = 0; i < nv; i++) {
    for (int j = 0; j < deg_[i]; j++) printf("%s%d", j ? "," : " ", adj[i][j]);
  }
  puts("");
}
// generic distinctness: space V of all (y,x) with dx=dy on nonmultiples (dx=-dy on the board in case B), over a large
// prime field; reject if a side is identically 0, two sides agree up to sign, or a rectangle is identically degenerate
typedef unsigned long long ull;
static const ull Q = 2147483647ULL;
static ull pw(ull b, ull e) {
  ull r = 1;
  for (b %= Q; e; e >>= 1, b = b * b % Q)
    if (e & 1) r = r * b % Q;
  return r;
}
static bool distinct(const array<int, 24> &yy, int e) {
  static int face[40][40];
  for (int i = 0; i < nv; i++)
    for (int j = 0; j < nv; j++) face[i][j] = -1;
  int nf = 0;
  for (int i = 0; i < nv; i++)
    for (int j = 0; j < deg_[i]; j++) {
      int a = i, b = adj[i][j];
      if (face[a][b] >= 0) continue;
      while (face[a][b] < 0) {
        face[a][b] = nf;
        int t = 0;
        while (adj[b][t] != a) t++;
        int c = adj[b][(t + 1) % deg_[b]];
        a = b;
        b = c;
      }
      nf++;
    }
  int n = nv + nf;
  static ull R[99][64];
  int m = 0;
  for (int f = 0; f < E; f++) {
    int u = eu[f], w = ew[f];
    if (yy[u] == yy[w]) continue;
    for (int j = 0; j < n; j++) R[m][j] = 0;
    ull one = 1, neg = Q - 1;
    R[m][w] = one;
    R[m][u] = neg;
    bool bd = (f == e);
    R[m][nv + face[u][w]] = (bd ? neg : one);
    R[m][nv + face[w][u]] = (R[m][nv + face[w][u]] + (bd ? one : neg)) % Q;
    m++;
  }
  int pc[99], r = 0;
  bool isp[64] = {0};
  for (int c = 0; c < n && r < m; c++) {
    int k = r;
    while (k < m && !R[k][c]) k++;
    if (k == m) continue;
    if (k != r)
      for (int j = 0; j < n; j++) swap(R[k][j], R[r][j]);
    ull iv = pw(R[r][c], Q - 2);
    for (int j = 0; j < n; j++) R[r][j] = R[r][j] * iv % Q;
    for (int i = 0; i < m; i++)
      if (i != r && R[i][c]) {
        ull g = Q - R[i][c];
        for (int j = 0; j < n; j++) R[i][j] = (R[i][j] + g * R[r][j]) % Q;
      }
    pc[r++] = c;
    isp[c] = 1;
  }
  // random points of V instead of a basis: three random vectors give fingerprints of linear forms
  static ull val[2][64];
  static mt19937_64 rng(1);
  for (int t = 0; t < 2; t++) {
    for (int c = 0; c < n; c++)
      if (!isp[c]) val[t][c] = rng() % Q;
    for (int i = 0; i < r; i++) {
      ull s = 0;
      for (int c = 0; c < n; c++)
        if (!isp[c]) s = (s + R[i][c] * val[t][c]) % Q;
      val[t][pc[i]] = (Q - s) % Q;
    }
  }
  set<pair<ull, ull>> seen;
  for (int f = 0; f < E; f++) {
    int u = eu[f], w = ew[f];
    ull a = (val[0][w] + Q - val[0][u]) % Q, b = (val[1][w] + Q - val[1][u]) % Q;
    if (!a && !b) return false;
    if (yy[u] == yy[w]) {
      int p = nv + face[u][w], q = nv + face[w][u];
      if (val[0][p] == val[0][q] && val[1][p] == val[1][q]) return false;
      continue;
    }
    if (f == e) continue;
    ull a2 = (Q - a) % Q, b2 = (Q - b) % Q;
    if (seen.count({a, b})) return false;
    seen.insert({a, b});
    seen.insert({a2, b2});
  }
  return true;
}
static bool canon(const array<int, 24> &y) { // up to units: first nonzero is the least in its unit orbit
  for (int i = 0; i < nv; i++)
    if (y[i]) {
      for (int u = 2; u < M; u++)
        if (u % P && u * y[i] % M < y[i]) return false;
      return true;
    }
  return false;
}
int main(int, char **v) {
  P = atoi(v[1]);
  X = atoi(v[2]);
  KA = atoi(v[3]);
  KB = atoi(v[4]);
  M = 1;
  for (int i = 0; i < X; i++) M *= P;
  for (int i = 0; i < M; i++) {
    int q = i, c = 0;
    if (!q)
      c = X;
    else
      while (q % P == 0) {
        q /= P;
        c++;
      }
    val_[i] = c;
    inv_[i] = 0;
    for (int j = 0; j < M; j++)
      if (i * j % M == 1 % M) inv_[i] = j;
  }
  char hd[15];
  if (fread(hd, 1, 15, stdin) != 15) return 1;
  int c;
  while ((c = getchar()) != EOF) {
    nv = c;
    E = 0;
    for (int i = 0; i < nv; i++) {
      deg_[i] = 0;
      int x;
      while ((x = getchar()) > 0) {
        adj[i][deg_[i]++] = x - 1;
        if (x - 1 > i) {
          eu[E] = i;
          ew[E++] = x - 1;
        }
      }
    }
    ng++;
    int n = nv - 1;
    static int L[40][40];
    memset(L, 0, sizeof L);
    for (int f = 0; f < E; f++) {
      L[eu[f]][eu[f]]++;
      L[ew[f]][ew[f]]++;
      L[eu[f]][ew[f]]--;
      L[ew[f]][eu[f]]--;
    }
    for (int e = -1; e < E; e++) {
      if (e >= 0 && KB < 0) break;
      if (e < 0 && KA < 0) continue;
      int s = e < 0 ? 0 : eu[e], t = e < 0 ? 0 : ew[e];
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          int q = L[i][j];
          if (e >= 0) {
            if (i == j && (i == s || i == t)) q -= 2;
            if ((i == s && j == t) || (i == t && j == s)) q += 2;
          }
          A[i][j] = ((q % M) + M) % M;
        }
      kernel(n);
      maxsol = max(maxsol, (long long)sol.size());
      for (auto &y : sol) {
        if (!canon(y)) continue;
        int k = 0;
        for (int f = 0; f < E; f++)
          if (y[eu[f]] != y[ew[f]]) k++;
        if (e < 0) {
          if (k == E || k == 0) continue;
          if (k <= KA && !distinct(y, -1)) continue;
          hA[k]++;
          if (k <= KA) dump('A', k, -1, y);
        } else {
          if (y[s] == y[t]) continue;
          k--;
          if (k <= KB && !distinct(y, e)) continue;
          hB[k]++;
          if (k <= KB) dump('B', k, e, y);
        }
      }
    }
  }
  fprintf(stderr, "m=%d graphs %lld A:", M, ng);
  for (int i = 0; i < 64; i++)
    if (hA[i]) fprintf(stderr, " %d:%lld", i, hA[i]);
  fprintf(stderr, "  B:");
  for (int i = 0; i < 64; i++)
    if (hB[i]) fprintf(stderr, " %d:%lld", i, hB[i]);
  fprintf(stderr, "  largest solution space %lld capped %lld\n", maxsol, capped);
}
