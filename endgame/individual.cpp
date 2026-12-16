/* Interpolation for fixed parent faces, one quadratic transfer per
 * edge. */
#include "shapes.cpp"
extern "C" void price_labeled(const i64 *T, const i64 *V, const i64 *Y,
                              const i64 *p, const i64 *b, const i64 *moves,
                              const i64 *cases, int n, int w, int C, i64 tol,
                              i64 *out, const i64 *edges, const i64 *boxes,
                              int split, i64 *extra) {
  assert(50 <= n && n <= 200 && C > 0 && C < 10000 && tol > 0 && tol < S &&
         (w == 0 || w == 1));
  for (int i = 0; i < 2 * (G + 1); i++) {
    auto g = p + stride * i;
    assert(0 < g[0] && g[0] < 5000000);
    for (int j = 1; j <= 5; j++)
      assert(-16 * S <= g[j] && g[j] <= 16 * S);
  }
  for (int i = 0; i < n; i++) {
    auto t = cases + 7 * i;
    if (t[0] != w)
      continue;
    Local q;
    q.T = T;
    q.V = V;
    q.Y = Y;
    q.p = p;
    q.M2 = C;
    q.tol = tol;
    q.w = w;
    for (int j = 0; j < 3; j++) {
      assert(t[j + 1] >= 0 && t[j + 1] < 27);
      i64 z = b[t[j + 1]];
      assert(-5 * A <= z && z <= 0);
      q.slope[j] = z;
      i64 id = t[j + 4];
      assert(-75 <= id && id <= 75 && id != 0);
      i64 sign = id > 0 ? 1 : -1;
      auto m = moves + 2 * (abs(id) - 1);
      assert(-2 * A <= m[0] && m[0] <= 2 * A && -2 * A <= m[1] &&
             m[1] <= 2 * A);
      int start = w && j == 0 ? G + 1 : 0;
      if (boxes) {
        auto t = boxes + 2 * (abs(id) - 1);
        assert(t[0] >= 0 && t[0] < t[1] && t[1] <= G);
        q.low[j] = start + t[0];
        q.high[j] = start + t[1];
      }
      constexpr i64 scale = G * 1000;
      constexpr wide divisor = wide(A) * scale * scale;
      for (int k = start; k <= start + G; k++) {
        auto g = p + stride * k;
        i64 x = g[0] - 720 * G;
        wide val = wide(sign) * S * x * (wide(m[0]) * scale + wide(m[1]) * x);
        i64 up = (val + (val > 0 ? divisor - 1 : 0)) / divisor;
        i64 price = edges ? edges[(abs(id) - 1) * (2 * G + 2) + k] : g[5];
        assert(-16 * S <= price && price <= 16 * S);
        q.values[j][k] = g[1] + price - up;
      }
    }
    q.box(w * (G + 1), 0, 0, G);
    assert(q.leaves && -1000 * S < q.least && q.least < 1000 * S);
    out[i] = q.least;
    if (split > 0) {
      assert(extra && split < G);
      for (int k = w; k < 3; k++) {
        if (q.low[k] >= split || q.high[k] <= split) {
          extra[i * 3 + k] = out[i];
          continue;
        }
        int old = q.low[k];
        q.record = q.least = INT64_MAX;
        q.leaves = 0;
        q.low[k] = split;
        q.box(w * (G + 1), 0, 0, G);
        assert(q.leaves && -1000 * S < q.least && q.least < 1000 * S);
        extra[i * 3 + k] = q.least;
        q.low[k] = old;
      }
    }
  }
}

extern "C" void price_fixed(const i64 *T, const i64 *V, const i64 *Y,
                            const i64 *p, const i64 *b, const i64 *moves,
                            const i64 *cases, int n, int w, int C, i64 tol,
                            i64 *out) {
  price_labeled(T, V, Y, p, b, moves, cases, n, w, C, tol, out, nullptr,
                nullptr, 0, nullptr);
}
