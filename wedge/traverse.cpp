/* Integer interpolation of the vertex-word certificate. */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using i64 = int64_t;
using wide = __int128;
using u64 = uint64_t;
constexpr int G = 4096, M = 65536;
constexpr i64 S = 1LL << 30, L = 1LL << 30, A = 1000000000000;
constexpr i64 den = 2LL * 1000000 * G * G;
constexpr int stride = 10;
static_assert(den < (1LL << 45));
struct Bound {
  const i64 *T, *V, *Y, *p, *labels, *pattern;
  int rows, patterns, w, M2;
  i64 off, tol;
  i64 *fail;
  u64 leaves = 0;
  i64 least = INT64_MAX;
  static i64 ceiling(wide x, i64 n) {
    assert(n > 0);
    return (i64)((x + (x > 0 ? n - 1 : 0)) / n);
  }
  i64 angle(int i, int j, int k) const {
    wide a = wide(T[i]) * den - wide(T[j]) * T[k];
    wide b = wide(V[j] + (a < 0)) * (V[k] + (a < 0));
    wide c = (L * a + (a > 0 ? b - 1 : 0)) / b;
    assert(c >= -L && c < L);
    i64 x = i64(c) + L, span = L / M;
    i64 l = x / span, r = x % span;
    assert(1000 * abs(l - M) <= 996 * M && 1000 * abs(l + 1 - M) <= 996 * M);
    return (Y[l] * (span - r) + Y[l + 1] * r) / span - 50;
  }
  i64 point(int i, int j, int k) {
    int id[] = {i, j, k};
    const i64 *g[] = {p + i * stride, p + j * stride, p + k * stride};
    i64 base = off, role[3][15], extra[3][2][15]{};
    for (int a = 0; a < 3; a++) {
      int b = (a + 1) % 3, c = (a + 2) % 3;
      i64 ang = angle(id[a], id[b], id[c]);
      i64 sum = g[b][0] * g[b][0] + g[c][0] * g[c][0];
      base += g[a][1] + g[a][5] - ceiling(wide(g[a][2]) * sum, den / 2);
      if (w && a == 0) {
        i64 x = sum - g[0][0] * g[0][0];
        base -= ceiling(wide(g[0][3] + (x > 0)) * x, g[1][0] * g[2][0]);
      }
      int u = w ? (a ? 12 : 6) : 0, v = w ? (a ? 15 : 12) : 6;
      for (int t = u; t < v; t++)
        role[a][t] = INT64_MIN;
      for (int z = 0; z < rows; z++) {
        const i64 *e = labels + 16 * z;
        i64 price = ceiling(wide(e[15]) * ang, A);
        for (int t = u; t < v; t++) {
          i64 val = e[t] + price;
          if (z < rows - 2)
            role[a][t] = max(role[a][t], val);
          else
            extra[a][z - (rows - 2)][t] = val;
        }
      }
    }
    i64 best = INT64_MAX;
    int idx = -1;
    for (int t = 0; t < patterns; t++) {
      const i64 *e = pattern + t * 3;
      i64 fees = 0;
      for (int a = 0; a < 3; a++)
        fees += w ? ((a && !e[a]) ? g[a][4] + 1 : 0) : (e[a] ? -g[a][4] : 0);
      i64 val = fees;
      for (int a = 0; a < 3; a++) {
        int b = (a + 1) % 3, c = (a + 2) % 3;
        int r;
        if (!w) {
          int q = e[b], s = e[c] ? 3 - e[c] : 0;
          r = max(q, s) * (max(q, s) + 1) / 2 + min(q, s);
        } else if (!a)
          r = 6 + max(e[b], e[c]) * (max(e[b], e[c]) + 1) / 2 + min(e[b], e[c]);
        else
          r = 12 + (e[3 - a] ? 3 - e[3 - a] : 0);
        i64 z = role[a][r];
        for (int x = 0; x < 2; x++) {
          if (!w) {
            if (r != 0 && r != 1 + 2 * x)
              continue;
          } else if (r != (x ? 12 : 6))
            continue;
          i64 y = extra[a][x][r];
          auto L0 = 6 + 2 * x, L1 = L0 + 1;
          if (!w) {
            if (!r)
              y -= min(g[b][L1], g[c][L1]);
            else
              y += g[e[b] ? b : c][L0] + g[e[b] ? c : b][L1] + 2;
          } else if (!a)
            y -= g[b][L0] + g[c][L0];
          else
            y -= g[3 - a][L0];
          z = max(z, y);
        }
        val += z;
      }
      if (-val < best) {
        best = -val;
        idx = t;
      }
    }
    i64 v = base + best;
    if (v < fail[0]) {
      fail[0] = v;
      fail[1] = i;
      fail[2] = j;
      fail[3] = k;
      fail[4] = idx;
      fail[5] = 0;
    }
    return v;
  }
  bool visit(int i, int j, int k, int n) {
    if (j < k || (!w && i < j))
      return true;
    i64 m = INT64_MAX;
    for (int a : {0, n})
      for (int b : {0, n})
        for (int c : {0, n})
          m = min(m, point(i + a, j + b, k + c));
    i64 loss =
        ceiling(wide(M2) * ((3 - w) * 319 * 319 + w * 186 * 186) * n * n * S,
                8000000LL * G * G);
    if (m - loss >= -tol) {
      leaves++;
      least = min(least, m - loss);
      return true;
    }
    if (n == 1 || m < -tol) {
      fail[6] = loss;
      return false;
    }
    for (int a : {0, n / 2})
      for (int b : {0, n / 2})
        for (int c : {0, n / 2})
          if (!visit(i + a, j + b, k + c, n / 2))
            return false;
    return true;
  }
};
extern "C" int verify(const i64 *T, const i64 *V, const i64 *Y, const i64 *p,
                      const i64 *labels, const i64 *pattern, int rows,
                      int patterns, int w, int M2, i64 off, i64 tol,
                      i64 *fail) {
  assert(rows >= 3 && patterns > 0 && (w == 0 || w == 1) && 0 < M2 &&
         M2 < 5000);
  assert(abs(off) < 64 * S && 0 < tol && tol < S);
  for (int j = 0; j < rows; j++) {
    const i64 *e = labels + 16 * j;
    assert(-5 * A <= e[15] && e[15] <= 0);
    for (int t = 0; t < 15; t++)
      assert(-8 * S <= e[t] && e[t] <= 8 * S);
  }
  for (int j = 0; j < patterns; j++)
    for (int t = 0; t < 3; t++) {
      assert(pattern[3 * j + t] >= 0 && pattern[3 * j + t] <= 2);
    }
  for (int j = 0; j < 2 * (G + 1); j++) {
    auto g = p + stride * j;
    assert(g[0] > 0 && g[0] < 5000000);
    for (int i = 1; i < stride; i++)
      assert(-8 * S <= g[i] && g[i] <= 8 * S);
  }
  Bound o{T, V, Y, p, labels, pattern, rows, patterns, w, M2, off, tol, fail};
  fail[0] = INT64_MAX;
  bool ok = o.visit(w * (G + 1), 0, 0, G);
  fail[7] = o.leaves;
  fail[8] = o.least;
  return ok;
}
