// Search with the edge rules (E) and (V), Lemma 4(a) and (b) of the paper. Program A: a state is a list of squares.
//
//   g++ -O2 -o pa pa.cc && ./pa 20
//
// Level n = 3, 4, ...: all arrangements of 1, ..., n in which each square touches a smaller one (corners count) and
// which pass the test `alive`. For n >= 17 each arrangement is then followed further by `impossible`.
// m is the smallest side not placed. A length is good if it is an unused side >= m, or larger than 2m.
//   Room  every concave corner has room for a square of side m.
//   (E)   an edge between two concave corners has good length.
//   (V)   if one convex vertex lies between two concave corners, one of the two edges at it has good length.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;

struct Square { int s, x, y; };
typedef vector<Square> State;
struct Corner { int t, x, y, room; };  // free cell in the copy turned by t; its tile extends to the right and up
const int FAR = 1 << 28;

// Turns: reflect in x (bit 0), reflect in y (bit 1), then exchange x and y (bit 2).
static State turned(State p, int t) {
  for (auto &a : p) {
    if (t & 1) a.x = -a.x - a.s;
    if (t & 2) a.y = -a.y - a.s;
    if (t & 4) swap(a.x, a.y);
  }
  return p;
}
static Square tile(const Corner &c, int s) {  // only for t < 4
  return {s, c.t & 1 ? -c.x - s : c.x, c.t & 2 ? -c.y - s : c.y};
}
static const Square *at(const State &p, int x, int y) {
  for (auto &a : p) if (a.x <= x && x < a.x + a.s && a.y <= y && y < a.y + a.s) return &a;
  return 0;
}
static bool isUsed(const State &p, int s) {
  for (auto &a : p) if (a.s == s) return true;
  return false;
}
static int smallestUnused(const State &p) {
  int m = 1;
  while (isUsed(p, m)) m++;
  return m;
}

// Length of the floor that starts at the free cell (x, y); `wall`: it ends at a covered cell and not at a drop.
static int floorLength(const State &p, int x, int y, bool &wall) {
  int u = x;
  for (;; u++) {
    if (at(p, u, y)) { wall = true; return u - x; }
    const Square *below = at(p, u, y - 1);
    if (!below) { wall = false; return u - x; }
    int end = below->x + below->s;  // jump to the end of this square or to the next covered cell
    for (auto &a : p) if (a.y <= y && y < a.y + a.s && a.x > u) end = min(end, a.x);
    u = end - 1;
  }
}
// Length of the wall below the convex vertex (x, y), whose left side is covered; `ground`: it ends at a covered cell.
static int wallLength(const State &p, int x, int y, bool &ground) {
  int v = y - 1;
  for (;;) {
    if (at(p, x, v)) { ground = true; return y - 1 - v; }
    const Square *left = at(p, x - 1, v);
    if (!left) { ground = false; return y - 1 - v; }
    int end = left->y - 1;
    for (auto &a : p) if (a.x <= x && x < a.x + a.s && a.y + a.s - 1 < v) end = max(end, a.y + a.s - 1);
    v = end;
  }
}

// Room, (E) and (V). Collects the concave corners if asked to.
static bool passes(const State &p, vector<Corner> *out) {
  int m = smallestUnused(p);
  auto good = [&](int length) { return length >= m && (length > 2 * m || !isUsed(p, length)); };
  for (int t = 0; t < 8; t++) {
    State q = turned(p, t);
    for (auto &a : q) for (auto &b : q) {
      int x = a.x + a.s, y = b.y + b.s, room = FAR;  // right of a, on top of b
      if (y < a.y || y >= a.y + a.s || x < b.x || x >= b.x + b.s) continue;
      for (auto &c : q) if (c.x + c.s > x && c.y + c.s > y) room = min(room, max(c.x - x, c.y - y));
      if (room <= 0) continue;
      if (room < m) return false;
      if (out && t < 4) out->push_back({t, x, y, room});
      bool wall, ground;
      int b1 = floorLength(q, x, y, wall);
      if (wall) { if (!good(b1)) return false; continue; }
      if (t >= 4) continue;
      int a1 = wallLength(q, x + b1, y, ground);
      if (ground && !good(b1) && !good(a1)) return false;
    }
  }
  return true;
}
// All sides s >= T behave alike (Lemma 5 of the paper), so T stands for all of them.
static int largeSide(const State &p) {
  int x0 = FAR, x1 = -FAR, y0 = FAR, y1 = -FAR;
  for (auto &a : p) {
    x0 = min(x0, a.x); x1 = max(x1, a.x + a.s);
    y0 = min(y0, a.y); y1 = max(y1, a.y + a.s);
  }
  int T = x1 - x0 + y1 - y0 + 4 * smallestUnused(p) + 10;
  while (isUsed(p, T)) T++;
  return T;
}
static bool possible(State p, const Corner &c, int s) {
  p.push_back(tile(c, s));
  return passes(p, 0);
}
// The rules, and at every concave corner at least one side that satisfies them.
static bool alive(const State &p, vector<Corner> &c) {
  c.clear();
  if (!passes(p, &c)) return false;
  int m = smallestUnused(p), T = largeSide(p);
  for (auto &k : c) {
    bool found = k.room >= T && possible(p, k, T);
    for (int s = m; s <= min(k.room, T) && !found; s++) found = !isUsed(p, s) && possible(p, k, s);
    if (!found) return false;
  }
  return true;
}
// Tries all tiles at a corner that admits only finitely many. False if no such corner is left on some branch.
static long nodes, open_;
static bool impossible(const State &p) {
  nodes++;
  vector<Corner> c;
  if (!alive(p, c)) return true;
  int m = smallestUnused(p), T = largeSide(p);
  vector<State> best;
  bool have = false;
  for (auto &k : c) {
    if (k.room >= T && possible(p, k, T)) continue;
    vector<State> list;
    for (int s = m; s <= min(k.room, T); s++) if (!isUsed(p, s) && possible(p, k, s)) {
      list.push_back(p);
      list.back().push_back(tile(k, s));
    }
    if (!have || list.size() < best.size()) { best = list; have = true; }
  }
  if (!have) { open_++; return false; }
  bool all = true;
  for (auto &q : best) all &= impossible(q);
  return all;
}

int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 20;
  vector<State> level{{{1, 0, 0}, {2, 1, 0}}, {{1, 0, 0}, {2, 1, 1}}};
  vector<Corner> c;
  for (int n = 3; n <= N; n++) {
    vector<State> next;
    for (auto &p : level) {
      set<pair<int, int>> seen;
      for (auto &a : p) for (int k = -n; k <= a.s; k++) {
        seen.insert({a.x - n, a.y + k}); seen.insert({a.x + a.s, a.y + k});
        seen.insert({a.x + k, a.y - n}); seen.insert({a.x + k, a.y + a.s});
      }
      for (auto &z : seen) {
        bool hit = false;
        for (auto &a : p) hit |= z.first < a.x + a.s && a.x < z.first + n && z.second < a.y + a.s && a.y < z.second + n;
        if (hit) continue;
        State r = p;
        r.push_back({n, z.first, z.second});
        if (alive(r, c)) next.push_back(r);
      }
    }
    level.swap(next);
    printf("n = %d: %zu", n, level.size());
    if (n >= 17) {
      nodes = open_ = 0;
      vector<State> left;
      for (auto &p : level) if (!impossible(p)) left.push_back(p);
      printf(", not refuted %zu (%ld nodes, %ld open ends)", left.size(), nodes, open_);
      for (auto &p : left) { printf("\n "); for (auto &a : p) printf(" %d@%d,%d", a.s, a.x, a.y); }
    }
    printf("\n");
    fflush(stdout);
  }
}
