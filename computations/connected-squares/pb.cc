// Search with the edge rules (E) and (V), Lemma 4(a) and (b) of the paper. Program B: a state is a grid of cells.
// Same levels, rules and case distinction as pa.cc, written separately; the numbers must agree.
//
//   g++ -O2 -o pb pb.cc && ./pb 20        (some minutes)
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <vector>
using namespace std;

const int H = 1200;
static unsigned char grid[2 * H][2 * H];  // 1 = covered
static unsigned char &cell(int x, int y) { return grid[y + H][x + H]; }

struct Square { int s, x, y; };
typedef vector<Square> State;  // always the squares that are on the grid
struct Corner { int x, y, dx, dy; };  // free; (x-dx, y) and (x, y-dy) are covered; the tile extends in direction (dx, dy)

static void paint(const Square &q, int c) { for (int j = 0; j < q.s; j++) memset(&cell(q.x, q.y + j), c, q.s); }
static bool isFree(const Square &q) {
  for (int j = 0; j < q.s; j++) if (memchr(&cell(q.x, q.y + j), 1, q.s)) return false;
  return true;
}
static Square tile(const Corner &c, int s) { return {s, c.dx > 0 ? c.x : c.x - s + 1, c.dy > 0 ? c.y : c.y - s + 1}; }
static set<int> sides(const State &p) {
  set<int> u;
  for (auto &q : p) u.insert(q.s);
  return u;
}
static int smallestUnused(const set<int> &u) {
  int m = 1;
  while (u.count(m)) m++;
  return m;
}
static vector<Corner> corners(const State &p) {
  set<array<int, 4>> found;
  auto look = [&](int x, int y) {
    if (cell(x, y)) return;
    for (int dx : {-1, 1}) for (int dy : {-1, 1}) if (cell(x - dx, y) && cell(x, y - dy)) found.insert({x, y, dx, dy});
  };
  for (auto &q : p) for (int i = 0; i < q.s; i++) {
    look(q.x + i, q.y - 1); look(q.x + i, q.y + q.s);
    look(q.x - 1, q.y + i); look(q.x + q.s, q.y + i);
  }
  vector<Corner> c;
  for (auto &f : found) c.push_back({f[0], f[1], f[2], f[3]});
  return c;
}
// Walks from the free cell (x, y) in direction (dx, dy) along covered cells on the side (bx, by).
struct Edge { int length; bool concave; };  // concave: the walk ends at a covered cell
static Edge walk(int x, int y, int dx, int dy, int bx, int by) {
  for (int k = 0;; k++, x += dx, y += dy) {
    if (cell(x, y)) return {k, true};
    if (!cell(x + bx, y + by)) return {k, false};
  }
}
static bool passes(const State &p) {
  auto u = sides(p);
  int m = smallestUnused(u);
  auto good = [&](int length) { return length >= m && (length > 2 * m || !u.count(length)); };
  for (auto &c : corners(p)) {
    if (!isFree(tile(c, m))) return false;
    Edge f = walk(c.x, c.y, c.dx, 0, 0, -c.dy), w = walk(c.x, c.y, 0, c.dy, -c.dx, 0);
    if (f.concave && !good(f.length)) return false;
    if (w.concave && !good(w.length)) return false;
    if (f.concave) continue;
    Edge g = walk(c.x + c.dx * f.length, c.y - c.dy, 0, -c.dy, -c.dx, 0);  // the edge beyond the convex vertex
    if (g.concave && !good(f.length) && !good(g.length)) return false;
  }
  return true;
}
static bool possible(State &p, const Square &q) {
  if (!isFree(q)) return false;
  paint(q, 1); p.push_back(q);
  bool r = passes(p);
  p.pop_back(); paint(q, 0);
  return r;
}
static int largeSide(const State &p, const set<int> &u) {
  int x0 = H, x1 = -H, y0 = H, y1 = -H;
  for (auto &q : p) {
    x0 = min(x0, q.x); x1 = max(x1, q.x + q.s);
    y0 = min(y0, q.y); y1 = max(y1, q.y + q.s);
  }
  int T = x1 - x0 + y1 - y0 + 4 * smallestUnused(u) + 10;
  while (u.count(T)) T++;
  if (max(max(-x0, x1), max(-y0, y1)) + T > H - 5) { fprintf(stderr, "grid too small\n"); exit(1); }
  return T;
}
// The possible sides at a corner. Returns true if arbitrarily large ones are possible.
static bool options(State &p, const Corner &c, vector<int> &list, bool all) {
  list.clear();
  auto u = sides(p);
  int T = largeSide(p, u);
  if (possible(p, tile(c, T))) return true;
  for (int s = smallestUnused(u); s < T && isFree(tile(c, s)); s++) if (!u.count(s) && possible(p, tile(c, s))) {
    list.push_back(s);
    if (!all) break;
  }
  return false;
}
static bool alive(State &p) {
  if (!passes(p)) return false;
  vector<int> list;
  for (auto &c : corners(p)) if (!options(p, c, list, false) && list.empty()) return false;
  return true;
}
static long nodes, open_;
static bool impossible(State &p) {
  nodes++;
  if (!alive(p)) return true;
  vector<int> list, best;
  Corner where{};
  bool have = false;
  for (auto &c : corners(p)) if (!options(p, c, list, true) && (!have || list.size() < best.size())) {
    have = true; best = list; where = c;
  }
  if (!have) { open_++; return false; }
  bool all = true;
  for (int s : best) {
    Square q = tile(where, s);
    paint(q, 1); p.push_back(q);
    all &= impossible(p);
    p.pop_back(); paint(q, 0);
  }
  return all;
}

int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 20;
  vector<State> level{{{1, 0, 0}, {2, 1, 0}}, {{1, 0, 0}, {2, 1, 1}}};
  for (int n = 3; n <= N; n++) {
    vector<State> next;
    size_t left = 0;
    nodes = open_ = 0;
    for (auto &p : level) {
      for (auto &q : p) paint(q, 1);
      set<pair<int, int>> seen;
      for (auto &q : p) for (int x = q.x - n; x <= q.x + q.s; x++) for (int y = q.y - n; y <= q.y + q.s; y++)
        if (x == q.x - n || x == q.x + q.s || y == q.y - n || y == q.y + q.s) seen.insert({x, y});
      for (auto &z : seen) {
        Square q{n, z.first, z.second};
        if (!isFree(q)) continue;
        paint(q, 1); p.push_back(q);
        if (alive(p)) {
          next.push_back(p);
          if (n >= 17 && !impossible(p)) left++;
        }
        p.pop_back(); paint(q, 0);
      }
      for (auto &q : p) paint(q, 0);
    }
    level.swap(next);
    printf("n = %d: %zu", n, level.size());
    if (n >= 17) printf(", not refuted %zu (%ld nodes, %ld open ends)", left, nodes, open_);
    printf("\n");
    fflush(stdout);
  }
}
