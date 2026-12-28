// The first search of Section 4 once more, organised differently from weak.cc: squares are looked up by their side, corners are
// found by testing free cells, and the room of a corner is found by trying the tiles. Same two rules (Room, Pairs).
//
//   g++ -O2 -std=c++17 -o weak2 weak2.cc && ./weak2 19
//
// It keeps an arrangement if no contradiction is found within 300 steps; at the last level there is no limit.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <optional>
#include <set>
#include <vector>

using Cell = std::pair<long, long>;
using Plane = std::map<long, Cell>;  // side -> lower left corner
constexpr long HUGE_SIDE = 1L << 40;

bool meets(long s, Cell p, long t, Cell q) {  // common interior point
  return p.first < q.first + t && q.first < p.first + s && p.second < q.second + t && q.second < p.second + s;
}
bool free_for(const Plane &w, long s, Cell p) {
  for (auto &[t, q] : w) if (meets(s, p, t, q)) return false;
  return true;
}
bool covered(const Plane &w, long x, long y) { return !free_for(w, 1, {x, y}); }

struct Corner { long x, y; int dx, dy; };  // a free cell; its tile extends in the directions dx and dy
Cell place(const Corner &c, long s) { return {c.dx > 0 ? c.x : c.x - s + 1, c.dy > 0 ? c.y : c.y - s + 1}; }

using Options = std::vector<std::pair<long, Cell>>;

// Tiles at c with unused side from m up to `most` that meet no placed square.
Options tiles(const Plane &w, const Corner &c, long m, long most) {
  Options o;
  for (long s = m; s <= most; s++) {
    if (w.count(s)) continue;
    if (!free_for(w, s, place(c, s))) {  // a longer tile meets the same square
      break;
    }
    o.push_back({s, place(c, s)});
  }
  return o;
}

std::optional<Options> shortest(const Plane &w) {
  long m = 1;
  while (w.count(m)) m++;
  std::optional<Options> best;
  auto offer = [&](Options o) { if (!best || o.size() < best->size()) best = std::move(o); };
  std::set<long> xs, ys;
  for (auto &[s, p] : w) {
    for (long x : {p.first - 1, p.first + s}) xs.insert(x);
    for (long y : {p.second - 1, p.second + s}) ys.insert(y);
  }
  for (int dx : {1, -1}) for (int dy : {1, -1}) {
    std::vector<Corner> cs;
    for (long x : xs) for (long y : ys)
      if (!covered(w, x, y) && covered(w, x - dx, y) && covered(w, x, y - dy)) cs.push_back({x, y, dx, dy});
    for (auto &c : cs) {
      if (!free_for(w, HUGE_SIDE, place(c, HUGE_SIDE))) offer(tiles(w, c, m, HUGE_SIDE));
      for (auto &e : cs) {
        long a = dx * (e.x - c.x), b = dy * (c.y - e.y);
        if (a <= 0 || b <= 0) continue;
        Options o = tiles(w, c, m, a);
        for (auto &t : tiles(w, e, m, b)) o.push_back(t);
        offer(std::move(o));
      }
    }
  }
  return best;
}

// True if every way to continue ends with an empty list. `steps` counts down.
bool contradiction(Plane &w, long &steps) {
  if (steps-- <= 0) return false;
  auto o = shortest(w);
  if (!o) return false;
  for (auto &[s, p] : *o) {
    w[s] = p;
    bool r = contradiction(w, steps);
    w.erase(s);
    if (!r) return false;
  }
  return true;
}

int main(int argc, char **argv) {
  long last = argc > 1 ? std::atol(argv[1]) : 19;
  std::vector<Plane> kept{{{1, {0, 0}}, {2, {1, 0}}}, {{1, {0, 0}}, {2, {1, 1}}}};
  for (long n = 3; n <= last; n++) {
    std::vector<Plane> next;
    for (auto &w : kept) {
      std::set<Cell> spots;
      for (auto &[s, p] : w) for (long i = -n; i <= s; i++) {  // all contacts, corners included
        spots.insert({p.first + i, p.second - n});
        spots.insert({p.first + i, p.second + s});
        spots.insert({p.first - n, p.second + i});
        spots.insert({p.first + s, p.second + i});
      }
      for (Cell c : spots) if (free_for(w, n, c)) {
        Plane v = w;
        v[n] = c;
        long steps = 300;
        if (!contradiction(v, steps)) next.push_back(v);
      }
    }
    kept.swap(next);
    std::printf("n = %ld: %zu kept\n", n, kept.size());
    std::fflush(stdout);
  }
  size_t left = 0;
  for (auto &w : kept) {
    long steps = 100000000;
    bool r = contradiction(w, steps);
    left += !r;
    std::printf("  %s after %ld steps\n", r ? "contradiction" : "undecided", 100000000 - steps);
  }
  std::printf("%zu undecided\n", left);
}
