// The first search of Section 4 of the paper: 1, ..., 19 cannot all stay together. It uses only two rules, not Lemma 6 or 7:
//   Room.  The tile at a concave corner starts there, has an unused side >= m and meets no placed square.
//   Pair.  Two concave corners with the same orientation have different tiles. If the second corner lies dx > 0 to the
//          side and dy > 0 below the first, sides s > dx and t > dy would overlap: so s <= dx or t <= dy.
// m is the smallest side not placed. Each rule leaves a finite list of tiles; the shortest list is tried first.
//
//   g++ -O2 -o weak weak.cc && ./weak 19 300 1000000
// Levels n = 3, 4, ...: every position of n touching a smaller square (corners count); a state is dropped if its case
// tree closes within 300 nodes. The states left at the last level get up to 1000000 nodes each.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;

struct Square { int s, x, y; };
typedef vector<Square> State;
struct Corner { int x, y, room; };  // free cell in a turned copy; its tile extends to the right and up
const int FAR = 1 << 28;

// Turn t = 0..3: reflect in x (bit 0) and in y (bit 1). Each turn is its own inverse.
static Square turn(Square q, int t) {
  if (t & 1) q.x = -q.x - q.s;
  if (t & 2) q.y = -q.y - q.s;
  return q;
}
static bool overlap(const Square &a, const Square &b) {
  return a.x < b.x + b.s && b.x < a.x + a.s && a.y < b.y + b.s && b.y < a.y + a.s;
}
static bool touch(const Square &a, const Square &b) {
  return a.x <= b.x + b.s && b.x <= a.x + a.s && a.y <= b.y + b.s && b.y <= a.y + a.s;
}
static bool isUsed(const State &p, int s) {
  for (auto &q : p) if (q.s == s) return true;
  return false;
}

// Concave corners whose left and lower neighbour cells are covered in the turned copy.
static vector<Corner> corners(const State &p) {
  vector<Corner> c;
  for (auto &a : p) for (auto &b : p) {
    int x = a.x + a.s, y = b.y + b.s, room = FAR;  // right of a, on top of b
    if (y < a.y || y >= a.y + a.s || x < b.x || x >= b.x + b.s) continue;
    for (auto &q : p) if (q.x + q.s > x && q.y + q.s > y) room = min(room, max(q.x - x, q.y - y));
    if (room > 0) c.push_back({x, y, room});
  }
  return c;
}

static long nodes, limit;
// 1: no tiling contains p. 0: undecided.
static bool closed(State &p) {
  if (++nodes > limit) return false;
  int m = 1;
  while (isUsed(p, m)) m++;
  vector<Square> best;
  bool have = false;
  for (int t = 0; t < 4; t++) {
    State q;
    for (auto &a : p) q.push_back(turn(a, t));
    vector<Corner> c = corners(q);
    auto tiles = [&](const Corner &k, int most, vector<Square> &list) {
      for (int s = m; s <= min(most, k.room); s++) if (!isUsed(p, s)) list.push_back(turn({s, k.x, k.y}, t));
    };
    auto offer = [&](const vector<Square> &list) {
      if (!have || list.size() < best.size()) { best = list; have = true; }
    };
    for (auto &k : c) {
      if (k.room < FAR) { vector<Square> list; tiles(k, k.room, list); offer(list); }
      for (auto &l : c) if (k.x < l.x && k.y > l.y) {
        vector<Square> list; tiles(k, l.x - k.x, list); tiles(l, k.y - l.y, list); offer(list);
      }
    }
    if (have && best.empty()) return true;
  }
  if (!have) return false;
  for (auto &a : best) {
    p.push_back(a);
    bool r = closed(p);
    p.pop_back();
    if (!r) return false;
  }
  return true;
}

int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 19;
  long small = argc > 2 ? atol(argv[2]) : 300, large = argc > 3 ? atol(argv[3]) : 1000000;
  vector<State> level{{{1, 0, 0}, {2, 1, 0}}, {{1, 0, 0}, {2, 1, 1}}};
  for (int n = 3; n <= N; n++) {
    vector<State> next;
    for (auto &p : level) {
      set<pair<int, int>> seen;
      for (auto &a : p) for (int x = a.x - n; x <= a.x + a.s; x++) for (int y = a.y - n; y <= a.y + a.s; y++) {
        Square q{n, x, y};
        if (!touch(q, a) || !seen.insert({x, y}).second) continue;
        bool hit = false;
        for (auto &b : p) hit |= overlap(q, b);
        if (hit) continue;
        State r = p;
        r.push_back(q);
        nodes = 0; limit = small;
        if (!closed(r)) next.push_back(r);
      }
    }
    level.swap(next);
    printf("n = %d: %zu left\n", n, level.size());
    fflush(stdout);
  }
  size_t left = 0;
  for (auto &p : level) {
    nodes = 0; limit = large;
    bool r = closed(p);
    left += !r;
    printf("  %s after %ld nodes\n", r ? "impossible" : "undecided", nodes);
  }
  printf("%zu of %zu undecided at n = %d\n", left, level.size(), N);
}
