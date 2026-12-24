// Searches for prefixes 1, ..., K of a tiling by different squares that stay connected, finds none,
// and writes the refutation as certificates for `ConnectedSquares.run`.
//
// Usage: certificates K LIMIT OUT.  Subtrees become pieces of their own so that
// certificates stay near LIMIT digits. OUT gets one line per piece: its number, m, the squares, the corners, the
// numbers of the pieces it uses, and the certificate in hexadecimal.
#include <bits/stdc++.h>
using namespace std;

const int INF = 1000000;
int K = 19;
struct Sq { int s, x, y; };
typedef array<int, 3> Key;  // cell (x, y) and direction: bit 0 left, bit 1 down
struct Corner { Key k; int room, lb; };
struct Search { int m; bitset<512> used; vector<Sq> st; map<Key, int> low; };

static Sq tile(const Key &c, int s) {
  return {s, c[2] & 1 ? c[0] - s + 1 : c[0], c[2] & 2 ? c[1] - s + 1 : c[1]};
}
static bool meets(const Sq &a, const Sq &b) {
  return a.x < b.x + b.s && b.x < a.x + a.s && a.y < b.y + b.s && b.y < a.y + a.s;
}
static bool touches(const Sq &a, const Sq &b) {
  return a.x <= b.x + b.s && b.x <= a.x + a.s && a.y <= b.y + b.s && b.y <= a.y + a.s;
}
static bool has(const Sq &a, int x, int y) {
  return a.x <= x && x < a.x + a.s && a.y <= y && y < a.y + a.s;
}
static bool fits(const Key &c, const Sq &q) {
  Sq t = tile(c, q.s);
  return t.x == q.x && t.y == q.y;
}
static int unused(const Search &a, int s) {
  s = max(s, a.m);
  while (a.used[s]) s++;
  return s;
}
static Search with(const Search &a, Sq q) {
  Search b = a;
  b.st.push_back(q);
  b.used[q.s] = 1;
  return b;
}
static int neighbour(const vector<Sq> &st, int x, int y) {
  for (int i = st.size() - 1; i >= 0; i--) if (has(st[i], x, y)) return i;
  return -1;
}
static bool isCorner(const vector<Sq> &st, size_t n, const Key &k) {
  bool h = false, v = false;
  for (size_t i = 0; i < n; i++) {
    if (has(st[i], k[0], k[1])) return false;
    h |= has(st[i], k[0] + (k[2] & 1 ? 1 : -1), k[1]);
    v |= has(st[i], k[0], k[1] + (k[2] & 2 ? 1 : -1));
  }
  return h && v;
}
static void corners(const Search &a, vector<Corner> &C) {
  C.clear();
  int N = a.st.size();
  static thread_local vector<Sq> r;
  r.resize(N);
  for (int t = 0; t < 4; t++) {
    for (int i = 0; i < N; i++) {
      r[i] = a.st[i];
      if (t & 1) r[i].x = -r[i].x - r[i].s;
      if (t & 2) r[i].y = -r[i].y - r[i].s;
    }
    for (int i = 0; i < N; i++) {
      int x = r[i].x + r[i].s, y0 = r[i].y, y1 = y0 + r[i].s;
      for (int j = 0; j < N; j++) {
        int y = r[j].y + r[j].s;
        if (y < y0 || y >= y1 || x < r[j].x || x >= r[j].x + r[j].s) continue;
        int room = INF;
        for (int k = 0; k < N && room > 0; k++) {
          int u = r[k].x - x, v = r[k].y - y;
          if (u + r[k].s > 0 && v + r[k].s > 0) room = min(room, max(u, v));
        }
        if (room <= 0) continue;
        Key key{t & 1 ? -x - 1 : x, t & 2 ? -y - 1 : y, t};
        auto it = a.low.find(key);
        C.push_back({key, room, unused(a, it == a.low.end() ? 0 : it->second)});
      }
    }
  }
}

// The tiles at A and B, of sides at least a and b, meet and cannot be one tile.
// `help` is a placed square that shows it, if one is needed.
static bool clash(const vector<Sq> &st, const Key &A, int a, const Key &B, int b, int &help) {
  help = 0;
  if (A == B || !meets(tile(A, a), tile(B, b))) return false;
  int d = A[2] ^ B[2];
  if (!d) return true;
  int s = d & 1 ? (A[2] & 1 ? A[0] - B[0] : B[0] - A[0]) + 1
                : (A[2] & 2 ? A[1] - B[1] : B[1] - A[1]) + 1;
  if (s < a || s < b) return true;
  Sq p = tile(A, s), q = tile(B, s);
  if (p.x != q.x || p.y != q.y) return true;
  for (size_t i = 0; i < st.size(); i++)
    if (st[i].s == s || meets(p, st[i])) { help = i; return true; }
  return false;
}
// ---------------------------------------------------------------- edges of the outline

// The edge that starts at a corner and runs away from it, along the floor (v = 1) or the wall (v = 0).
// `end` is the first cell in line with it that is occupied or has no floor. `length` is INF
// if the known part of the outline does not end the edge.
struct Edge { int length = 0; bool walled = false; Key end{}; };
static Edge edge(const vector<Sq> &st, const Key &c, bool v) {
  int step = (v ? c[2] & 1 : c[2] & 2) ? -1 : 1, down = (v ? c[2] & 2 : c[2] & 1) ? 1 : -1;
  int x = c[0], y = c[1];
  Edge e;
  auto end = [&](const Sq &q) { int l = v ? q.x : q.y; return step > 0 ? l + q.s : l - 1; };
  for (;;) {
    int p = v ? x : y;
    if (neighbour(st, x, y) >= 0) { e.walled = true; break; }
    int i = v ? neighbour(st, x, y + down) : neighbour(st, x + down, y);
    if (i < 0) break;
    int to = end(st[i]);
    for (auto &q : st) {  // a placed square may stand on the floor before its end
      int a = v ? q.x : q.y, b = v ? q.y : q.x, w = v ? y : x;
      if (b > w || w >= b + q.s) continue;
      int first = step > 0 ? a : a + q.s - 1;
      if ((first - p) * step > 0 && (to - first) * step > 0) to = first;
    }
    e.length += abs(to - p);
    (v ? x : y) = to;
  }
  e.end = {x, y, c[2]};
  return e;
}
static int placed(const vector<Sq> &st, int s) {
  for (size_t i = 0; i < st.size(); i++) if (st[i].s == s) return i;
  return -1;
}
// No tiles of different unused sides fit exactly on an edge of length l: l is used and at most 2 m.
static bool unfillable(const Search &a, int l) { return l <= 2 * a.m && placed(a.st, l) >= 0; }

struct Bound {  // side at least b at the corner k
  Key k{};
  int b = 0;
  // The corner may lie between a placed square and the tile at the corner `from`, of side at least `reach`.
  bool derived = false;
  Key from{};
  int reach = 0;
};
struct Leaf {  // a contradiction from the bounds c and d
  enum { BLOCKED, CLASH, VERTEX, WALLED } kind = BLOCKED;
  Bound c, d;
  bool v = false;                 // WALLED: the edge is a floor
};
static bool usesTwo(const Leaf &l) { return l.kind == Leaf::CLASH || l.kind == Leaf::VERTEX; }
static int roomAt(const vector<Sq> &st, const Key &k) {
  int room = INF;
  for (auto &q : st) {
    int u = k[2] & 1 ? k[0] - q.x - q.s + 1 : q.x - k[0], v = k[2] & 2 ? k[1] - q.y - q.s + 1 : q.y - k[1];
    if (u + q.s > 0 && v + q.s > 0) room = min(room, max(u, v));
  }
  return room;
}

// A corner with its two edges.
struct Site { Corner c; Edge e[2]; bool derived; Key from; int reach; };
static Site site(const vector<Sq> &st, const Corner &c) {
  return {c, {edge(st, c.k, false), edge(st, c.k, true)}, false, {}, 0};
}
static Bound bound(const Site &s, int b) { return {s.c.k, b, s.derived, s.from, s.reach}; }

// The tile at the corner passes the end of the edge: its side is larger, or the edge is unfillable.
// `need` is the bound at the corner that shows it.
static bool passes(const Search &a, int l, int lb, int &need) {
  need = a.m;
  if (unfillable(a, l)) return true;
  need = max(a.m, l + 1);
  return l < lb;
}
template <class F> static void contradictions(const Search &a, const vector<Corner> &C, F found) {
  static thread_local vector<Site> E;
  E.clear();
  for (auto &c : C) E.push_back(site(a.st, c));
  // The tile at a corner passes the end of an edge; the cell on the other side of the edge is a corner.
  for (size_t i = 0; i < C.size(); i++) for (int v = 0; v < 2; v++) {
    Edge e = E[i].e[v];
    if (e.walled || e.length >= C[i].lb) continue;
    Key k = e.end;
    if (v) k[1] += k[2] & 2 ? 1 : -1; else k[0] += k[2] & 1 ? 1 : -1;
    k[2] ^= v ? 2 : 1;
    Site s = site(a.st, {k, roomAt(a.st, k), unused(a, 0)});
    s.derived = true; s.from = C[i].k; s.reach = max(a.m, e.length + 1);
    E.push_back(s);
  }
  for (auto &s : E) {
    if (s.c.lb > s.c.room) { Leaf l; l.c = bound(s, s.c.room + 1); if (found(l)) return; }
    for (int v = 0; v < 2; v++) if (s.e[v].walled && unfillable(a, s.e[v].length)) {
      Leaf l; l.kind = Leaf::WALLED; l.c = bound(s, a.m); l.v = v;
      if (found(l)) return;
    }
  }
  int h;
  for (size_t i = 0; i < E.size(); i++) for (size_t j = 0; j < E.size(); j++) {
    const Key &c = E[i].c.k, &d = E[j].c.k;
    int p = E[i].c.lb, q = E[j].c.lb;
    if (i < j && clash(a.st, c, p, d, q, h)) {
      while (p > a.m && clash(a.st, c, p - 1, d, q, h)) p--;
      while (q > a.m && clash(a.st, c, p, d, q - 1, h)) q--;
      Leaf l; l.kind = Leaf::CLASH; l.c = bound(E[i], p); l.d = bound(E[j], q);
      if (found(l)) return;
    }
    if (c[2] != d[2]) continue;
    const Edge &e = E[i].e[1], &f = E[j].e[0];
    if (e.walled || f.walled || !e.length || !f.length || e.end != f.end) continue;
    int x, y;
    if (passes(a, e.length, p, x) && passes(a, f.length, q, y)) {
      Leaf l; l.kind = Leaf::VERTEX; l.c = bound(E[i], x); l.d = bound(E[j], y);
      if (found(l)) return;
    }
  }
}
static bool dead(const Search &a, vector<Corner> &C) {
  corners(a, C);
  bool r = false;
  contradictions(a, C, [&](const Leaf &) { return r = true; });
  return r;
}
// The cheapest contradiction in a dead state.
static Leaf leaf(const Search &a, const vector<Corner> &C) {
  Leaf best;
  int bc = INF;
  auto cost = [&](int b) { return 6 + 4 * max(0, b - a.m); };
  contradictions(a, C, [&](const Leaf &l) {
    auto one = [&](const Bound &b) { return cost(b.b) + (b.derived ? cost(b.reach) : 0); };
    int k = one(l.c) + (usesTwo(l) ? one(l.d) : 0) + (l.kind == Leaf::VERTEX ? 4 : 0);
    if (k < bc) bc = k, best = l;
    return false;
  });
  return best;
}

typedef map<Key, int> Need;
struct Node;
struct Step {
  enum { RAISE, FORCE, GROW } kind;
  Key k{}; int s = 0; Leaf l;             // RAISE: side s is impossible at k. FORCE: only side s is possible
  vector<pair<int, Leaf>> others;   // FORCE: the other sides
  size_t before = 0; bool keep = true; Need need;
};
struct Node {
  vector<Step> steps;
  enum { LEAF, APART, NEXT, BRANCH } end;
  Leaf l; int side = 0;
  vector<pair<Key, unique_ptr<Node>>> at;
  Key k{}; vector<tuple<int, Leaf, unique_ptr<Node>>> sides;  // BRANCH: the sides at k, then the leaf l
  vector<pair<Sq, unique_ptr<Node>>> away;
  Need need, cover;  // bounds used anywhere, and those used to exclude positions
};

int NEAR = 17, LARGE = 100;
// All sides up to m + reach are tried at a corner with much room.
static int reach(int m) { return m < NEAR ? 11 : 30; }

// The least bound at c that is impossible, if there is one, with a contradiction.
static int limit(const Search &a, const Corner &c, Leaf &l) {
  vector<Corner> D;
  Search b = a;
  int far = c.room < INF ? c.room + 1 : 0;
  if (!far) {
    int x0 = INF, x1 = -INF, y0 = INF, y1 = -INF;
    for (auto &q : a.st) {
      x0 = min(x0, q.x); x1 = max(x1, q.x + q.s); y0 = min(y0, q.y); y1 = max(y1, q.y + q.s);
    }
    far = max(x1 - x0, y1 - y0) + 1;
    b.low[c.k] = far;
    if (!dead(b, D)) return INF;
  }
  int lo = c.lb, hi = far;  // lo is possible, hi is not
  while (hi - lo > 1) {
    int mid = (lo + hi) / 2;
    b.low[c.k] = mid;
    (dead(b, D) ? hi : lo) = mid;
  }
  b.low[c.k] = hi;
  dead(b, D);
  l = leaf(b, D);
  return hi;
}

// Search from a; true if a contradiction was found without placing the next square.
static bool propagate(Search &a, Node &n) {
  vector<Corner> C, D;
  for (;;) {
    if (dead(a, C)) { n.end = Node::LEAF; n.l = leaf(a, C); return true; }
    bool change = false, placed = false;
    for (auto &c : C) {
      Leaf last;
      int lb = c.lb, end = limit(a, c, last);
      if (end > LARGE) end = INF;
      for (;;) {
        if (lb >= end) { n.end = Node::LEAF; n.l = last; return true; }
        if (end == INF && lb > a.m + reach(a.m)) break;
        Search b = with(a, tile(c.k, lb));
        if (!dead(b, D)) break;
        Step s; s.kind = Step::RAISE; s.k = c.k; s.s = lb; s.l = leaf(b, D); s.before = a.st.size();
        n.steps.push_back(s);
        lb = unused(a, lb + 1);
      }
      if (lb > c.lb) { a.low[c.k] = lb; c.lb = lb; change = true; }
      if (end == INF) continue;
      vector<pair<int, Leaf>> others;
      bool only = true;
      for (int s = lb + 1; s < end && only; s++) {
        if (a.used[s]) continue;
        Search b = with(a, tile(c.k, s));
        if (dead(b, D)) others.push_back({s, leaf(b, D)}); else only = false;
      }
      if (only) {
        Step s; s.kind = Step::FORCE; s.k = c.k; s.s = lb; s.l = last; s.others = others;
        s.before = a.st.size();
        n.steps.push_back(s);
        a = with(a, tile(c.k, lb));
        placed = true;
        break;
      }
    }
    if (!placed && !change) return false;
  }
}

static void addNeed(Need &n, const Key &k, int b) { int &v = n[k]; v = max(v, b); }
static void addNeed(Need &n, const Leaf &l) {
  for (auto *b : {&l.c, &l.d}) {
    if (b == &l.d && !usesTwo(l)) break;
    if (b->derived) addNeed(n, b->from, b->reach); else addNeed(n, b->k, b->b);
  }
}
static void restrict(Need &n, const vector<Sq> &st, size_t len) {
  for (auto it = n.begin(); it != n.end();)
    if (isCorner(st, len, it->first)) ++it; else it = n.erase(it);
}

static int lineEnd(const Key &k, int b, bool v) {
  Sq t = tile(k, b);
  return v ? t.y + b : t.x + b;
}
static vector<array<int, 4>> lines(const Sq &q, int m) {  // vertical?, fixed, low, high
  return {{1, q.x - m, q.y - m, q.y + q.s}, {1, q.x + q.s, q.y - m, q.y + q.s},
          {0, q.y - m, q.x - m, q.x + q.s}, {0, q.y + q.s, q.x - m, q.x + q.s}};
}

long nodes = 0, survivors = 0;
static unique_ptr<Node> solve(Search a) {
  nodes++;
  auto n = make_unique<Node>();
  vector<Corner> C;
  for (;;) {
    bool grew = false;
    while (a.used[a.m]) {
      Sq q{}; bool t = false;
      for (auto &p : a.st) if (p.s == a.m) q = p;
      for (auto &p : a.st) if (p.s < a.m && touches(p, q)) t = true;
      if (!t && a.m <= K) { n->end = Node::APART; n->side = a.m; goto done; }
      Step s; s.kind = Step::GROW; s.before = a.st.size();
      n->steps.push_back(s);
      a.m++;
      grew = true;
    }
    if (!grew) break;
    if (propagate(a, *n)) goto done;
  }
  if (a.m > K) {
    // Try all sides at a corner with the fewest possible sides.
    n->end = Node::BRANCH;
    corners(a, C);
    vector<Corner> D;
    vector<pair<int, Leaf>> best;
    size_t fewest = INF;
    int start = 0;
    for (auto &c : C) {
      Leaf last;
      int end = limit(a, c, last);
      if (end == INF) continue;
      vector<pair<int, Leaf>> sides;
      size_t open = 0;
      for (int s = c.lb; s < end; s++) {
        if (a.used[s]) continue;
        Search b = with(a, tile(c.k, s));
        if (dead(b, D)) sides.push_back({s, leaf(b, D)}); else open++, sides.push_back({-s, {}});
      }
      if (open < fewest) fewest = open, best = sides, n->k = c.k, n->l = last, start = c.lb;
    }
    if (fewest == (size_t)INF) { survivors++; return n; }
    for (auto &[s, l] : best) {
      unique_ptr<Node> ch;
      if (s < 0) {
        ch = solve(with(a, tile(n->k, -s)));
        for (auto &e : ch->need) addNeed(n->need, e.first, e.second);
      } else addNeed(n->need, l);
      n->sides.emplace_back(abs(s), l, move(ch));
    }
    addNeed(n->need, n->l);
    n->need[n->k] = start;
    goto done;
  }
  {
    n->end = Node::NEXT;
    int m = a.m;
    corners(a, C);
    for (auto &c : C) if (c.lb == m) {
      auto ch = solve(with(a, tile(c.k, m)));
      for (auto &e : ch->need) addNeed(n->need, e.first, e.second);
      addNeed(n->need, c.k, m);
      n->at.push_back({c.k, move(ch)});
      c.lb = m + 1;
      a.low[c.k] = m + 1;
    }
    Need &wn = n->cover;
    set<pair<int, int>> seen;
    for (auto &q : a.st) if (q.s < m) for (auto &l : lines(q, m)) for (int t = l[2]; t <= l[3];) {
      Sq p = l[0] ? Sq{m, l[1], t} : Sq{m, t, l[1]};
      int end = -1; const Corner *by = 0;
      for (auto &r : a.st) if (meets(r, p)) end = max(end, l[0] ? r.y + r.s : r.x + r.s);
      if (end < 0) {
        int bestb = INF;
        for (auto &c : C) if (meets(tile(c.k, c.lb), p)) {
          int b = c.lb, e = lineEnd(c.k, b, l[0]);
          while (b > m + 1 && meets(tile(c.k, b - 1), p) && lineEnd(c.k, b - 1, l[0]) == e) b--;
          if (e > end || (e == end && b < bestb)) end = e, bestb = b, by = &c;
        }
        if (by) addNeed(wn, by->k, bestb);
      }
      if (end >= 0) { t = end; continue; }
      if (seen.insert({p.x, p.y}).second) {
        auto ch = solve(with(a, p));
        for (auto &e : ch->need) addNeed(n->need, e.first, e.second);
        n->away.push_back({p, move(ch)});
      }
      t++;
    }
    for (auto &e : wn) addNeed(n->need, e.first, e.second);
  }
done:
  if (n->end == Node::LEAF) addNeed(n->need, n->l);
  restrict(n->need, a.st, a.st.size());
  for (int i = n->steps.size() - 1; i >= 0; i--) {
    Step &s = n->steps[i];
    restrict(n->need, a.st, s.before);
    if (s.kind == Step::RAISE) {
      auto it = n->need.find(s.k);
      s.keep = it != n->need.end() && it->second > s.s;
      if (s.keep) { addNeed(n->need, s.l); restrict(n->need, a.st, s.before); }
    } else if (s.kind == Step::FORCE) {
      addNeed(n->need, s.k, s.s);
      for (auto &o : s.others) addNeed(n->need, o.second);
      addNeed(n->need, s.l);
      n->need[s.k] = min(n->need[s.k], s.s);
      restrict(n->need, a.st, s.before);
    }
    s.need = n->need;
  }
  return n;
}

// ---------------------------------------------------------------- writing

struct Fact { Key k; int b; };
struct Ctx { int m; vector<Sq> st; vector<Fact> f; };
struct Out { vector<int> d; vector<pair<size_t, int>> uses; };
struct Piece { Ctx c; Out o; };
vector<Piece> pieces;
size_t LIMIT;
long ops[12], steps;

static void op(Out &o, int k) { ops[k]++; o.d.push_back(k); }
static int factAt(const Ctx &c, const Key &k) {
  for (int i = c.f.size() - 1; i >= 0; i--) if (c.f[i].k == k) return i;
  return -1;
}
static int sqIx(const Ctx &c, int i) { return c.st.size() - 1 - i; }
static int factIx(const Ctx &c, int i) { return c.f.size() - 1 - i; }
static int side(const Ctx &c, int s) {
  for (size_t i = 0; i < c.st.size(); i++) if (c.st[i].s == s) return i;
  fprintf(stderr, "side %d is not placed\n", s);
  abort();
}
static void raise(Ctx &c, Out &o, int i, int b) {
  while (c.f[i].b < b) {
    int j = side(c, c.f[i].b);
    op(o, 3); o.d.push_back(factIx(c, i)); o.d.push_back(sqIx(c, j));
    c.f[i].b++;
  }
}
static int ensure(Ctx &c, Out &o, const Key &k, int b) {
  int i = factAt(c, k);
  if (i < 0) {
    if (!isCorner(c.st, c.st.size(), k)) { fprintf(stderr, "no corner\n"); abort(); }
    op(o, 11);
    o.d.push_back(k[2]); o.d.push_back(k[0]); o.d.push_back(k[1]);
    o.d.push_back(sqIx(c, neighbour(c.st, k[0] + (k[2] & 1 ? 1 : -1), k[1])));
    o.d.push_back(sqIx(c, neighbour(c.st, k[0], k[1] + (k[2] & 2 ? 1 : -1))));
    i = c.f.size();
    c.f.push_back({k, c.m});
  }
  raise(c, o, i, b);
  return i;
}
static int ensure(Ctx &c, Out &o, const Bound &b) {
  if (!b.derived) return ensure(c, o, b.k, b.b);
  int j = ensure(c, o, b.from, b.reach), i = factAt(c, b.k);
  if (i < 0) {
    bool v = (b.k[2] ^ b.from[2]) == 2;  // the tile at `from` is above or below
    int p = v ? neighbour(c.st, b.k[0] + (b.k[2] & 1 ? 1 : -1), b.k[1])
              : neighbour(c.st, b.k[0], b.k[1] + (b.k[2] & 2 ? 1 : -1));
    op(o, 10); o.d.push_back(b.k[2]); o.d.push_back(b.k[0]); o.d.push_back(b.k[1]); o.d.push_back(v);
    o.d.push_back(sqIx(c, p)); o.d.push_back(factIx(c, j));
    i = c.f.size();
    c.f.push_back({b.k, c.m});
  }
  raise(c, o, i, b.b);
  return i;
}
// The proof that the tile at the corner k passes the end of the edge `e`.
static void writePasses(const Ctx &c, Out &o, const Key &k, int bound, const Edge &e, bool v) {
  o.d.push_back(e.length);
  if (e.length < bound) { o.d.push_back(0); return; }
  o.d.push_back(sqIx(c, side(c, e.length)) + 1);
  int down = (v ? k[2] & 2 : k[2] & 1) ? 1 : -1, end = v ? e.end[0] : e.end[1], from = v ? k[0] : k[1];
  int lo = min(from, end + 1), hi = max(from, end - 1);
  while (lo <= hi) {
    int i = v ? neighbour(c.st, lo, k[1] + down) : neighbour(c.st, k[0] + down, lo);
    o.d.push_back(sqIx(c, i));
    lo = v ? c.st[i].x + c.st[i].s : c.st[i].y + c.st[i].s;
  }
}
static void write(Ctx c, Out &o, const Leaf &l) {
  int i = ensure(c, o, l.c);
  if (l.kind == Leaf::WALLED) {
    Edge e = edge(c.st, l.c.k, l.v);
    op(o, 9); o.d.push_back(factIx(c, i)); o.d.push_back(l.v);
    o.d.push_back(sqIx(c, neighbour(c.st, e.end[0], e.end[1])));
    writePasses(c, o, l.c.k, 0, e, l.v);
    return;
  }
  if (l.kind == Leaf::VERTEX) {
    int j = ensure(c, o, l.d);
    op(o, 8); o.d.push_back(factIx(c, i)); o.d.push_back(factIx(c, j));
    writePasses(c, o, l.c.k, c.f[i].b, edge(c.st, l.c.k, true), true);
    writePasses(c, o, l.d.k, c.f[j].b, edge(c.st, l.d.k, false), false);
    return;
  }
  if (l.kind == Leaf::BLOCKED) {
    for (size_t j = 0; j < c.st.size(); j++)
      if (meets(tile(l.c.k, c.f[i].b), c.st[j]) && (c.st[j].s < c.f[i].b || !fits(l.c.k, c.st[j]))) {
        op(o, 0); o.d.push_back(factIx(c, i)); o.d.push_back(sqIx(c, j));
        return;
      }
    fprintf(stderr, "not blocked\n"); abort();
  }
  int j = ensure(c, o, l.d), h;
  if (!clash(c.st, l.c.k, c.f[i].b, l.d.k, c.f[j].b, h)) { fprintf(stderr, "no clash\n"); abort(); }
  op(o, 1); o.d.push_back(factIx(c, i)); o.d.push_back(factIx(c, j)); o.d.push_back(sqIx(c, h));
}
static void place(Ctx &c, const Key &k, int s) { c.st.push_back(tile(k, s)); }
static void exclude(Ctx &c, Out &o, const Key &k, int s, const Leaf &l) {
  int i = ensure(c, o, k, s);
  if (c.f[i].b > s) return;
  op(o, 2); o.d.push_back(factIx(c, i));
  Ctx d = c; place(d, k, s); write(d, o, l);
  c.f[i].b = s + 1;
}
static void writeNode(Ctx c, Out &o, const Node &n, size_t from);
static void child(const Ctx &c, Out &o, const Node &n) {
  Out p;
  writeNode(c, p, n, 0);
  if (p.d.size() > LIMIT || (p.d.size() > LIMIT / 10 && o.d.size() + p.d.size() > LIMIT)) {
    op(o, 7); o.uses.push_back({o.d.size(), (int)pieces.size()}); o.d.push_back(0);
    pieces.push_back({c, p});
    return;
  }
  for (auto &u : p.uses) o.uses.push_back({u.first + o.d.size(), u.second});
  o.d.insert(o.d.end(), p.d.begin(), p.d.end());
}
static void supply(Ctx &c, Out &o, const Need &n) {
  for (auto &e : n) if (factAt(c, e.first) < 0 && isCorner(c.st, c.st.size(), e.first))
    ensure(c, o, e.first, 0);
}
static void writeNode(Ctx c, Out &o, const Node &n, size_t from) {
  for (size_t i = from; i < n.steps.size(); i++) {
    const Step &s = n.steps[i];
    if (s.kind == Step::GROW) {
      op(o, 4); o.d.push_back(sqIx(c, side(c, c.m))); c.m++;
    } else {
      if (!s.keep) continue;
      supply(c, o, s.need);
      if (s.kind == Step::RAISE) { exclude(c, o, s.k, s.s, s.l); continue; }
      int j = ensure(c, o, s.k, s.s);
      if (c.f[j].b != s.s) { fprintf(stderr, "bound\n"); abort(); }
      op(o, 2); o.d.push_back(factIx(c, j));
      Ctx d = c; place(d, s.k, s.s); writeNode(d, o, n, i + 1);
      c.f[j].b++;
      for (auto &e : s.others) exclude(c, o, s.k, e.first, e.second);
      write(c, o, s.l);
      return;
    }
  }
  if (n.end == Node::LEAF) { write(c, o, n.l); return; }
  if (n.end == Node::APART) { op(o, 5); o.d.push_back(sqIx(c, side(c, n.side))); return; }
  supply(c, o, n.need);
  if (n.end == Node::BRANCH) {
    for (auto &[s, l, ch] : n.sides) {
      if (!ch) { exclude(c, o, n.k, s, l); continue; }
      int i = ensure(c, o, n.k, s);
      if (c.f[i].b != s) { fprintf(stderr, "bound\n"); abort(); }
      op(o, 2); o.d.push_back(factIx(c, i));
      Ctx d = c; place(d, n.k, s); child(d, o, *ch);
      c.f[i].b++;
    }
    write(c, o, n.l);
    return;
  }
  int m = c.m;
  for (auto &e : n.at) {
    int i = ensure(c, o, e.first, m);
    op(o, 2); o.d.push_back(factIx(c, i));
    Ctx d = c; place(d, e.first, m); child(d, o, *e.second);
    c.f[i].b++;
  }
  for (auto &e : n.cover) ensure(c, o, e.first, e.second);
  op(o, 6); o.d.push_back(n.away.size());
  for (auto &e : n.away) {
    o.d.push_back(e.first.x); o.d.push_back(e.first.y);
    Ctx d = c; d.st.push_back(e.first); child(d, o, *e.second);
  }
  for (int qi = c.st.size() - 1; qi >= 0; qi--) if (c.st[qi].s < m) for (auto &l : lines(c.st[qi], m))
    for (int t = l[2]; t <= l[3];) {
      Sq p = l[0] ? Sq{m, l[1], t} : Sq{m, t, l[1]};
      int end = -1, code = -1;
      for (size_t i = 0; i < c.st.size(); i++) if (meets(c.st[i], p)) {
        int e = l[0] ? c.st[i].y + c.st[i].s : c.st[i].x + c.st[i].s;
        if (e > end) end = e, code = 4 * sqIx(c, i);
      }
      for (size_t i = 0; i < c.f.size(); i++) if (c.f[i].b > m && meets(tile(c.f[i].k, c.f[i].b), p)) {
        int e = lineEnd(c.f[i].k, c.f[i].b, l[0]);
        if (e > end) end = e, code = 4 * factIx(c, i) + 1;
      }
      if (code < 0) for (size_t i = 0; i < n.away.size(); i++)
        if (n.away[i].first.x == p.x && n.away[i].first.y == p.y)
          end = t + 1, code = 4 * (n.away.size() - 1 - i) + 2;
      if (code < 0) { fprintf(stderr, "uncovered position\n"); abort(); }
      steps++;
      o.d.push_back(code);
      t = end;
    }
}

int main(int argc, char **argv) {
  K = atoi(argv[1]);
  LIMIT = atol(argv[2]);
  if (argc > 4) NEAR = atoi(argv[4]);
  FILE *f = fopen(argv[3], "w");
  for (int y : {512, 513}) {
    Search b;
    b.m = 2;
    b = with(with(b, {1, 512, 512}), {2, 513, y});
    auto n = solve(b);
    if (survivors) { printf("%ld survivors\n", survivors); return 1; }
    Ctx c{2, b.st, {}};
    Out o;
    writeNode(c, o, *n, 0);
    pieces.push_back({c, o});
  }
  size_t digits = 0, big = 0;
  for (size_t i = 0; i < pieces.size(); i++) {
    Piece &p = pieces[i];
    digits += p.o.d.size();
    big = max(big, p.o.d.size());
    vector<int> h;
    for (auto &u : p.o.uses) { p.o.d[u.first] = h.size(); h.push_back(u.second); }
    fprintf(f, "%zu %d ", i, p.c.m);
    for (int j = p.c.st.size() - 1; j >= 0; j--) fprintf(f, "%s%d,%d,%d", j + 1 < (int)p.c.st.size() ? ";" : "", p.c.st[j].s, p.c.st[j].x, p.c.st[j].y);
    fprintf(f, " ");
    if (p.c.f.empty()) fprintf(f, "-");
    for (int j = p.c.f.size() - 1; j >= 0; j--) fprintf(f, "%s%d,%d,%d,%d,%d", j + 1 < (int)p.c.f.size() ? ";" : "", p.c.f[j].k[2] & 1, p.c.f[j].k[2] >> 1, p.c.f[j].k[0], p.c.f[j].k[1], p.c.f[j].b);
    fprintf(f, " ");
    if (h.empty()) fprintf(f, "-");
    for (size_t j = 0; j < h.size(); j++) fprintf(f, "%s%d", j ? "," : "", h[j]);
    fprintf(f, " 0x");
    for (int j = p.o.d.size() - 1; j >= 0; j--) {
      if (p.o.d[j] < 0 || p.o.d[j] > 4095) { fprintf(stderr, "digit %d\n", p.o.d[j]); return 1; }
      fprintf(f, "%03x", p.o.d[j]);
    }
    fprintf(f, "\n");
  }
  fclose(f);
  printf("K %d: %ld nodes, %zu pieces, %zu digits, largest piece %zu\n", K, nodes, pieces.size(), digits, big);
  const char *names[] = {"blocked", "clash", "split", "skip", "grow", "apart", "next", "known", "vertex", "walled", "derived", "corners"};
  for (int i = 0; i < 12; i++) printf("%s %ld, ", names[i], ops[i]);
  printf("walk steps %ld\n", steps);
}
