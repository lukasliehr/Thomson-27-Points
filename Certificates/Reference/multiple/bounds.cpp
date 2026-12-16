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
struct Bounds {
  const i64 *T, *V, *Y, *p, *h, *box, *center, *cross;
  const i64 den = 2LL * 1000000 * G * G;
  int idx = 0;
  i64 tol, best = INT64_MAX, bottom = INT64_MAX;
  uint64_t leaves = 0;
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
  i64 point(int i, int j, int k) const {
    i64 total = S * (p[i] + p[G + 1 + j] + p[2 * (G + 1) + k]);
    if (idx == 1)
      i += G + 1;
    if (idx == 2)
      j += G + 1;
    if (idx == 3)
      k += G + 1;
    i64 diff[3] = {i64(wide(T[i]) * S / den) - center[0],
                   i64(wide(T[j]) * S / den) - center[1],
                   i64(wide(T[k]) * S / den) - center[2]};
    for (int z = 0; z < 3; z++) {
      total +=
          i64((wide(cross[z]) * diff[(z + 1) % 3] * diff[(z + 2) % 3]) / S);
    }
    total -= 16 * S;
    return total + h[0] * angle(i, j, k) + h[1] * angle(j, k, i) +
           h[2] * angle(k, i, j);
  }
  void visit(int i, int j, int k, int n) {
    if (i + n <= box[0] || i >= box[1] || j + n <= box[2] || j >= box[3] ||
        k + n <= box[4] || k >= box[5])
      return;
    i64 m = INT64_MAX;
    for (int x = i; x <= i + n; x += n)
      for (int y = j; y <= j + n; y += n)
        for (int z = k; z <= k + n; z += n) {
          i64 v = point(x, y, z);
          if (x >= box[0] && x <= box[1] && y >= box[2] && y <= box[3] &&
              z >= box[4] && z <= box[5])
            best = std::min(best, v);
          m = std::min(m, v);
        }
    i64 denom = 8LL * 1000000 * G * G;
    i64 penalty = i64(
        (wide(3) * (idx ? 208 : 28) * 319 * 319 * S * S * n * n + denom - 1) /
        denom);
    i64 low = m - penalty;
    if (n == 1 || low >= best - tol) {
      bottom = std::min(bottom, low);
      ++leaves;
      return;
    }
    for (int a : {0, n / 2})
      for (int b : {0, n / 2})
        for (int c : {0, n / 2})
          visit(i + a, j + b, k + c, n / 2);
  }
};
extern "C" i64 lower(const i64 *T, const i64 *V, const i64 *Y, const i64 *p,
                     const i64 *h, const i64 *box, i64 tol, uint64_t *leaves,
                     int index, const i64 *center, const i64 *cross) {
  Bounds q{T, V, Y, p, h, box, center, cross};
  assert(index >= 0 && index <= 3);
  q.idx = index;
  q.tol = tol;
  assert(tol > 0 && tol <= S * S);
  for (int i = 0; i < 3; i++) {
    assert(0 <= center[i] && center[i] <= S && -2 * S <= cross[i] &&
           cross[i] <= 2 * S);
    assert(0 <= h[i] && h[i] <= S);
    assert(0 <= box[2 * i] && box[2 * i] < box[2 * i + 1] &&
           box[2 * i + 1] <= G);
  }
  for (int i = 0; i < 3 * (G + 1); i++)
    assert(-8 * S <= p[i] && p[i] <= 8 * S);
  for (int n = G / 4, ib = 0, jb = 0, kb = 0; n >= 1; n /= 2) {
    int bi = ib, bj = jb, bk = kb;
    for (int i = -2; i <= 2; ++i)
      for (int j = -2; j <= 2; ++j)
        for (int k = -2; k <= 2; ++k) {
          int a = std::clamp(ib + n * (i + (n == G / 4 ? 2 : 0)), int(box[0]),
                             int(box[1]));
          int b = std::clamp(jb + n * (j + (n == G / 4 ? 2 : 0)), int(box[2]),
                             int(box[3]));
          int c = std::clamp(kb + n * (k + (n == G / 4 ? 2 : 0)), int(box[4]),
                             int(box[5]));
          i64 v = q.point(a, b, c);
          if (v < q.best) {
            q.best = v;
            bi = a;
            bj = b;
            bk = c;
          }
        }
    ib = bi;
    jb = bj;
    kb = bk;
  }
  q.visit(0, 0, 0, G);
  assert(q.leaves && q.bottom != INT64_MAX);
  *leaves = q.leaves;
  return q.bottom;
}
