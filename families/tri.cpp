/* Generate an exact cover of triangular sphere graphs with degrees 4 to 7.
 A rooted triangle determines a full labeling, compared exactly on completion.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using mask = uint32_t;
constexpr int N = 27;
mask point(int x) { return 1u << x; }
int target[8], high, low, rootdeg;
uint64_t nodes = 0, leaves = 0, outputs = 0;
FILE *out = nullptr;
struct Graph {
  mask a[N]{};
  uint8_t d[N]{};
  void join(int u, int v) {
    a[u] |= point(v);
    a[v] |= point(u);
    d[u]++;
    d[v]++;
  }
  mask cm(int u, int v) const { return a[u] & a[v]; }
  bool canonical(int x, int y, int z, unsigned char *best,
                 bool force = false) const {
    // False means a strictly larger code was seen.
    int v[N], b[N], c[N], ptr = 0;
    int id[N]{};
    auto add = [&](int i, int j, int k) {
      if (id[i])
        return;
      v[ptr] = i;
      b[i] = j;
      c[i] = k;
      id[i] = ++ptr;
    };
    add(x, y, z);
    add(y, z, x);
    add(z, x, y);
    int h = 0;
    for (int i = 0; i < ptr; ++i) {
      int u = v[i], j = b[u], k = c[u];
      mask seen = 0;
      auto put = [&](int a) {
        if (!force) {
          if (best[h] < a)
            return false;
          if (best[h] > a)
            force = true;
        }
        best[h++] = a;
        return true;
      };
      if (!put('A' + d[u]))
        return false;
      for (int l = 0; l < d[u]; ++l) {
        assert((a[u] & point(j)) && (a[u] & point(k)) && !(seen & point(j)) &&
               id[j] > 0);
        seen |= point(j);
        if (!put('a' - 1 + id[j]))
          return false;
        add(k, u, j);
        mask m = cm(k, u) & ~point(j);
        assert(has_single_bit(m));
        j = k;
        k = countr_zero(m);
      }
      assert(j == b[u] && k == c[u]);
    }
    assert(ptr == N && h == 177);
    return true;
  }
  void complete() const {
    ++leaves;
    unsigned char ref[178], test[178];
    canonical(0, 1, 2, ref, true);
    for (int i = 0; i < N; ++i)
      if (d[i] == rootdeg)
        for (mask m = a[i]; m; m &= m - 1) {
          int j = countr_zero(m);
          for (mask s = cm(i, j); s; s &= s - 1) {
            int k = countr_zero(s);
            if (i == 0 && j == 1 && k == 2)
              continue;
            // Compare using the same ordered traversal as the starting root.
            // Only output the smallest.
            if (d[j] > d[1] || d[j] == d[1] && d[k] > d[2])
              continue;
            if (d[j] < d[1] || d[j] == d[1] && d[k] < d[2])
              return;
            copy(ref, ref + 177, test);
            if (canonical(i, j, k, test) && !equal(ref, ref + 177, test))
              return;
          }
        }
    ++outputs;
    if (out) {
      ref[177] = '\n';
      assert(fwrite(ref, 178, 1, out) == 1);
    }
  }
};
struct Disk {
  int len;
  int v[N];
  int get(int i) const { return v[i >= len ? i - len : i]; }
};
Disk stackD[128];
struct Node {
  Graph g;
  int n;

  int occ[N]{};
  int nh = 0;
  int holes[N]{};
  bool link(int u, int v) {
    if (g.a[u] & point(v) || g.d[u] >= high || g.d[v] >= high)
      return false;
    mask common = g.cm(u, v);
    if (popcount(common) > 2)
      return false;
    for (mask w = common; w; w &= w - 1) {
      int k = countr_zero(w);
      if (popcount(g.cm(k, u)) >= 2 || popcount(g.cm(k, v)) >= 2)
        return false;
    }
    g.join(u, v);
    return true;
  }
  void adddisk(int slot, const Disk &old, int beg, int len) {
    if (len < 4)
      return;
    Disk &D = stackD[slot];
    D.len = len;
    holes[nh++] = slot;
    for (int i = 0; i < len; ++i) {
      int u = old.get(beg + i);
      D.v[i] = u;
      occ[u]++;
    }
  }
  void walk(int next) {
    ++nodes;
    assert(next + 1 < 128);
    // The remaining number of vertices of each degree must be available.
    int counts[8]{};
    int now7 = 0, now6 = 0;
    for (int i = 0; i < n; ++i) {
      int d = g.d[i];
      if (!occ[i]) {
        if (d < low || ++counts[d] > target[d])
          return;
      } else {
        if (d == 7)
          ++now7;
        if (d == 6)
          ++now6;
      }
    }
    if (counts[7] + now7 > target[7] ||
        counts[6] + counts[7] + now7 + now6 > target[6] + target[7])
      return;
    if (nh == 0) {
      if (n == N)
        g.complete();
      return;
    }
    // Closed neighbors of the root cannot eventually beat the recorded ordered
    // root.
    if (!occ[1] && !occ[2]) {
      if (g.d[rootdeg] < g.d[2] && !occ[rootdeg])
        return;
      for (int i = 2; i <= rootdeg; ++i)
        if (!occ[i] && g.d[i] < g.d[1])
          return;
    }
    int best = -100, pos = 0, sel = 0;
    for (int i = 0; i < nh; ++i) {
      const Disk &D = stackD[holes[i]];
      for (int j = 0; j < D.len; ++j) {
        int a = D.v[j], b = D.get(j + 1);
        // Every 3-cycle is facial. An edge on a hole of length >=4 has only one
        // known triangle.
        if (popcount(g.cm(a, b)) > 1)
          return;
        int score = max(g.d[a], g.d[b]) * 200 + min(g.d[a], g.d[b]) * 8 - D.len;
        if (score > best)
          best = score, pos = j, sel = i;
      }
    }
    const Disk &D = stackD[holes[sel]];
    holes[sel] = holes[--nh];
    for (int i = 0; i < D.len; ++i)
      --occ[D.v[i]];
    int a = D.v[pos], b = D.get(pos + 1);
    bool anew = g.d[a] < high, bnew = g.d[b] < high;
    if (n < N && anew && bnew) {
      Node p = *this;
      int c = p.n++;
      p.g.join(a, c);
      p.g.join(c, b);
      Disk &h = stackD[next];
      h.len = D.len + 1;
      h.v[0] = c;
      p.occ[c]++;
      for (int i = 1; i <= D.len; ++i) {
        int u = D.get(pos + i);
        h.v[i] = u;
        p.occ[u]++;
      }
      p.holes[p.nh++] = next;
      p.walk(next + 1);
    }
    for (int j = 2; j < D.len; ++j) {
      if (j == 2 && !occ[b] && g.d[b] < low)
        continue;
      if (j == D.len - 1 && !occ[a] && g.d[a] < low)
        continue;
      if ((j > 2 && !bnew) || (j < D.len - 1 && !anew))
        continue;
      int c = D.get(pos + j);
      if (g.d[c] + (j > 2) + (j < D.len - 1) > high)
        continue;
      Node p = *this;
      if (j > 2 && !p.link(b, c))
        continue;
      if (j < D.len - 1 && !p.link(c, a))
        continue;
      p.adddisk(next, D, pos + 1, j);
      p.adddisk(next + 1, D, pos + j, D.len - j + 1);
      p.walk(next + 2);
    }
  }
};
#ifdef NDEBUG
#error Enable assertions to run the census
#endif
int main(int argc, char **argv) {
  if (argc < 3)
    return 1;
  int a = atoi(argv[1]), b = atoi(argv[2]);
  assert(a >= 0 && b >= 0 && a + b <= 4);
  target[4] = a;
  target[7] = b;
  target[5] = 12 - 2 * a + b;
  target[6] = N - target[4] - target[5] - target[7];
  low = a > 0 ? 4 : 5;
  high = b > 0 ? 7 : 6;
  rootdeg = a ? 4 : b ? 7 : 5;
  Node p;
  p.n = rootdeg + 1;
  stackD[0].len = rootdeg;
  p.holes[p.nh++] = 0;
  for (int i = 1; i <= rootdeg; ++i) {
    p.g.join(0, i);
    p.g.join(i, i % rootdeg + 1);
    p.occ[i] = 1;
    stackD[0].v[i - 1] = i;
  }
  if (argc > 3) {
    out = fopen(argv[3], "wb");
    assert(out);
  }
  p.walk(1);
  printf("%d %d nodes %llu leaves %llu outputs %llu\n", a, b,
         (long long unsigned)nodes, (long long unsigned)leaves,
         (long long unsigned)outputs);
  if (out)
    assert(fclose(out) == 0);
}
