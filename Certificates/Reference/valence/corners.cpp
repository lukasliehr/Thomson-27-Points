#include <cstdio>
/* Integer interpolation of three angular terms. The caller supplies
 lower univariate tables and a lower table for acos. */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
using i64 = int64_t;
using wide = __int128;
constexpr int G = 2048, M = 65536;
constexpr i64 S = 1LL << 28, L = 1LL << 30;
static_assert(L % M == 0);
#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using namespace std;
constexpr int K = 4;
constexpr i64 A = 1000000000000;
using u64 = uint64_t;
struct Bound {
  const i64 *T, *V, *Y, *p, *labels, *pattern, *fees;
  const i64 den = 2LL * 1000000 * G * G;
  int classes, nlab, ntr, ww, M2;
  i64 tol;
  u64 leaves = 0;
  static i64 ceilq(wide x, i64 n) {
    assert(n > 0);
    return i64((x + (x > 0 ? n - 1 : 0)) / n);
  }
  static constexpr int stride = 21;
  i64 angle(int i, int j, int k) const {
    wide a = wide(T[i]) * den - wide(T[j]) * T[k];
    wide b = wide(V[j] + (a < 0)) * (V[k] + (a < 0));
    // Upper directed division, C++ truncates towards zero.
    wide c = (L * a + (a > 0 ? b - 1 : 0)) / b;
    assert(c >= -L && c < L);
    i64 x = i64(c) + L, span = L / M;
    i64 l = x / span, w = x % span;
    // |acos''|<1600 on [-.996,.996].
    assert(1000 * std::abs(l - M) <= 996 * M &&
           1000 * std::abs(l + 1 - M) <= 996 * M);
    return (Y[l] * (span - w) + Y[l + 1] * w) / span - 13;
  }

  i64 point(int x, int y, int z) const {
    const int idx[] = {x, y, z};
    const i64 *g[] = {p + stride * x, p + stride * y, p + stride * z};
    i64 length[3], hinge[3];
    for (int i = 0; i < 3; i++) {
      length[i] = g[i][0];
      hinge[i] = g[i][1];
    }
    i64 side[3][K], score = 0;
    for (int i = 0; i < 3; i++) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      i64 q = angle(idx[i], idx[j], idx[k]);
      i64 h = (hinge[j] + hinge[k]) * (ww ? -1 : 1) + (ww ? 0 : 2);
      for (int a = 0; a < classes; a++)
        side[i][a] = INT64_MIN;
      for (int t = 0; t < nlab; t++) {
        const i64 *row = labels + 6 * t;
        wide val = wide(row[1 + (ww ? (i == 0 ? 1 : 2) : 0)]) * S +
                   wide(row[4]) * q + wide(row[5]) * h;
        side[i][row[0]] = max(side[i][row[0]], ceilq(val, A));
      }
      i64 total = length[j] * length[j] + length[k] * length[k];
      score += g[i][2] - ceilq(wide(g[i][3]) * total, 1000000LL * G * G);
      if (ww && i == 0) {
        i64 a = total - length[0] * length[0];
        score -= ceilq(wide(g[i][4] + (a > 0)) * a, length[1] * length[2]);
      }
    }
    i64 m = INT64_MAX;
    for (int t = 0; t < ntr; t++) {
      const i64 *c = pattern + t * 3;
      i64 v = g[0][5 + 4 * c[1] + c[2]] + g[1][5 + 4 * c[2] + c[0]] +
              g[2][5 + 4 * c[0] + c[1]];
      v -= side[0][c[0]] + side[1][c[1]] + side[2][c[2]];
      m = min(m, v - fees[t]);
    }
    return m + score;
  }
  i64 smallest = INT64_MAX;
  bool visit(int i, int j, int k, int n) {
    if (j < k || (!ww && i < j))
      return true;
    i64 m = INT64_MAX;
    for (int x = i; x <= i + n; x += n)
      for (int y = j; y <= j + n; y += n)
        for (int z = k; z <= k + n; z += n) {
          m = min(m, point(x, y, z));
        }
    i64 loss =
        ceilq(wide(M2) * ((3 - ww) * 319 * 319 + ww * 186 * 186) * n * n * S,
              8000000LL * G * G);
    if (m - loss >= -tol) {
      ++leaves;
      smallest = min(smallest, m - loss);
      return true;
    }
    if (n == 1 || m < -tol) {
      fprintf(stderr, "bad %d %d %d %d m=%lld loss=%lld\n", i, j, k, n,
              (long long)m, (long long)loss);
      smallest = min(smallest, m - loss);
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
extern "C" int verify(const i64 *T, const i64 *V, const i64 *Y, const i64 *grid,
                      const i64 *labels, const i64 *pattern, const i64 *fees,
                      int classes, int rows, int ntr, int ww, int M2, i64 tol,
                      u64 *leaves, i64 *minp) {
  assert((ww == 0 || ww == 1) && classes >= 1 && classes <= 4 && ntr >= 1 &&
         rows >= 1 && tol > 0 && tol < S && M2 > 0 && M2 < 2000);
  for (int j = 0; j < ntr; j++)
    assert(fees[j] >= -16 * S && fees[j] <= 16 * S);
  for (int i = 0; i < 3 * ntr; i++)
    assert(pattern[i] >= 0 && pattern[i] < classes);
  for (int a = 0; a < classes; a++) {
    int found = 0;
    for (int t = 0; t < rows; t++) {
      i64 c = labels[6 * t];
      assert(c >= 0 && c < classes);
      if (c == a)
        found++;
      for (int j = 1; j <= 5; j++)
        assert(labels[6 * t + j] >= -8 * A && labels[6 * t + j] <= 8 * A);
      assert(labels[6 * t + 4] <= 0 && labels[6 * t + 5] >= 0 &&
             labels[6 * t + 5] <= A);
    }
    assert(found);
  }
  for (int i = 0; i < 2 * (G + 1); i++) {
    const i64 *h = grid + 21 * i;
    assert(h[0] > 0 && h[0] < 3000000);
    for (int j = 1; j < 21; j++)
      assert(-16 * S <= h[j] && h[j] <= 16 * S);
  }
  Bound o{
      T,       V,    Y,   grid, labels, pattern, fees, 2LL * 1000000 * G * G,
      classes, rows, ntr, ww,   M2,     tol};
  bool ok = o.visit(ww * (G + 1), 0, 0, G);
  *leaves = o.leaves;
  *minp = o.smallest;
  return ok;
}
