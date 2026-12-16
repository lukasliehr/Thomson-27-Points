/* A capped depth-first search for a dual matching consistent with all
   surviving vertex states. Reaching the cap keeps the case open. */
#include "parent.hpp"
struct Problem {
  int q, n = 0, budget = 0;
  Edge active[M];
  Word allowed[N]{};
  int x[N]{}, y[N]{};
  const Parent &p;
  const vector<array<int, 4>> &bounds;
  Problem(const Parent &data, const vector<array<int, 4>> &profiles)
      : p(data), bounds(profiles) {}
  bool permits(int i, int r, int s) const {
    // At some later point the numbers of tips and endpoints can only increase.
    if (r > 7 || s > 3)
      return false;
    return (allowed[i] >> (4 * r)) & (0x11111111u * (16 - (1u << s)));
  }
  bool done() const {
    array<int, 4> count{};
    for (int i = 0; i < N; i++) {
      assert(x[i] <= 7 && y[i] <= 3);
      if (!(allowed[i] >> (4 * x[i] + y[i]) & 1))
        return false;
      int d = p.d[i] - y[i];
      assert(d >= 4 && d <= 7);
      count[d - 4]++;
    }
    return find(bounds.begin(), bounds.end(), count) != bounds.end();
  }
  bool visit(int start, int missing, Mask used) {
    if (missing == 0)
      return done();
    if (--budget < 0)
      return true;
    for (int a = start; a + missing <= n; a++) {
      auto [i, j, u, v, f] = active[a];
      if (f & used)
        continue;
      if (!permits(i, x[i], y[i] + 1) || !permits(j, x[j], y[j] + 1) ||
          !permits(u, x[u] + 1, y[u]) || !permits(v, x[v] + 1, y[v]))
        continue;
      ++y[i];
      ++y[j];
      ++x[u];
      ++x[v];
      if (visit(a + 1, missing - 1, used | f))
        return true;
      --y[i];
      --y[j];
      --x[u];
      --x[v];
    }
    return false;
  }
  bool possible(int size) {
    if (bounds.empty())
      return false;
    q = size;
    int lowerX = 0, lowerY = 0;
    for (int i = 0; i < N; i++) {
      if (!allowed[i])
        return false;
      lowerX += countr_zero(allowed[i]) / 4;
      int s = 0;
      while (!(allowed[i] & (0x11111111u << s)))
        ++s;
      lowerY += s;
    }
    if (lowerX > 2 * q || lowerY > 2 * q)
      return false;
    for (auto e : p.E)
      if (permits(e.i, 0, 1) && permits(e.j, 0, 1) && permits(e.u, 1, 0) &&
          permits(e.v, 1, 0))
        active[n++] = e;
    if (n < q)
      return false;
    int xx[N]{}, yy[N]{};
    for (int a = 0; a < n; a++) {
      auto e = active[a];
      xx[e.u]++;
      xx[e.v]++;
      yy[e.i]++;
      yy[e.j]++;
    }
    Word force = 0;
    for (int i = 0; i < N; i++) {
      Word next = 0;
      for (int a = 0; a <= min(xx[i], q); a++)
        for (int b = 0; b <= min({3, yy[i], q - a}); b++)
          next |= 1u << (4 * a + b);
      allowed[i] &= next;
      if (!allowed[i])
        return false;
      if (!(allowed[i] & 1))
        force |= 1u << i;
    }
    if (force) {
      auto hit = [&](Edge e) {
        return popcount(
            force & ((1u << e.u) | (1u << e.v) | (1u << e.i) | (1u << e.j)));
      };
      sort(active, active + n, [&](Edge a, Edge b) { return hit(a) > hit(b); });
      int t = 0;
      for (int a = 0; a < q; a++)
        t += hit(active[a]);
      if (t < popcount(force))
        return false;
    }
    budget = (q <= 2 ? 100 : 64);
    return visit(0, q, 0);
  }
};
int main(int argc, char **argv) {
  assert(argc == 4 || argc == 6);
  ifstream input(argv[1]);
  ofstream output(argv[2], ios::binary);
  assert(input && output);
  bool generate = argc == 4;
  ifstream table;
  vector<array<int, 4>> profiles[7];
  vector<array<Word, 7>> rules;
  if (!generate) {
    table.open(argv[3], ios::binary);
    assert(table);
    int types = table.get();
    assert(types > 0 && types <= 255);
    rules.resize(types);
    for (auto &line : rules)
      table.read((char *)line.data(), 28);
    ifstream counts(argv[4]);
    assert(counts);
    string key = argv[5];
    int z, q, r, a, b;
    array<int, 4> h{};
    while (counts >> z >> h[0] >> h[1] >> h[2] >> h[3] >> q >> r >> a >> b) {
      assert(r == 0 && 1 <= q && q <= 7);
      if (z == 0 && key == to_string(a) + to_string(b))
        profiles[q - 1].push_back(h);
    }
    assert(counts.eof());
  }
  string code;
  while (getline(input, code)) {
    Parent p;
    p.read(code);
    if (generate) {
      for (auto x : p.desc)
        output.write((char *)x.data(), 6);
      continue;
    }
    int mask = table.get();
    assert(0 <= mask && mask <= 127);
    int idx[N];
    for (int &i : idx) {
      i = table.get();
      assert(i >= 0 && i < int(rules.size()));
    }
    for (int q = 0; q < 7; q++)
      if ((mask >> q) & 1) {
        Problem problem(p, profiles[q]);
        for (int i = 0; i < N; i++)
          problem.allowed[i] = rules[idx[i]][q];
        if (!problem.possible(q + 1))
          mask ^= 1 << q;
      }
    output.put(mask);
  }
  assert(input.eof());
  if (!generate)
    assert(table.get() == -1);
  output.close();
  assert(output.good());
}
