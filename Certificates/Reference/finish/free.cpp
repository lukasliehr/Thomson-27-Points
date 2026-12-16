/* Certified scalar minima on the pairs outside a fixed triangular hull. */
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using i64 = int64_t;
using wide = __int128;
constexpr i64 A = 1000000000000;
constexpr i64 P = 1LL << 44;
extern "C" void lower(const i64 *kernel, const i64 *quad, const i64 *coeff,
                      const i64 *ranges, int d, int n, int count, i64 *prices) {
  assert(1 <= d && d <= 36 && n >= 1024 && n <= 131072 && count == 276);
  for (int k = 0; k <= n; k++)
    for (int i = 0; i < d + 1; i++)
      assert(-2 * P <= kernel[k * (d + 1) + i] &&
             kernel[k * (d + 1) + i] <= 2 * P);
  for (int j = 0; j < 5; j++)
    assert(-5 * A <= quad[j] && quad[j] <= 5 * A);
  for (int e = 0; e < count; e++) {
    auto r = ranges + 4 * e;
    i64 l = r[0], h = r[1], kind = r[2], loss = r[3];
    assert(0 <= l && l < h && h <= n && 0 <= kind && kind <= 3 && loss >= 0 &&
           loss < A);
    auto c = coeff + e * (d + 1);
    i64 lost = 0;
    for (int i = 0; i <= d; i++) {
      assert(-5 * A <= c[i] && c[i] <= 5 * A);
      lost += min(c[i], i64(0));
    }
    wide best = wide(1) << 115;
    for (int k = l; k <= h; k++) {
      auto t = kernel + k * (d + 1);
      wide val = 0;
      for (int j = 0; j <= d; j++)
        val += wide(c[j]) * t[j];
      i64 scale = 10LL * n;
      wide den = wide(1000) * scale * scale;
      i64 x = 9LL * n + 11LL * k;
      wide sq = wide(1000) * x * x;
      wide v = 0;
      if (kind & 1)
        v = max(v, quad[0] * (wide(1085) * scale * scale - sq));
      if (kind & 2)
        for (int j : {1, 3})
          v = max(v, quad[j] * den - quad[j + 1] * sq);
      val -= ((v + den - 1) / den) * P;
      best = min(best, val);
    }
    wide result = best + lost;
    prices[e] = (i64)((result - (result < 0 ? P - 1 : 0)) / P) - loss;
  }
}
