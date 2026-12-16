/* Apply the integer wedge interpolation to a fixed slope at each vertex. */
#include "../wedge/traverse.cpp"
#include <omp.h>
struct Local : Bound {
  i64 slope[3];
  i64 values[3][2 * G + 2];
  i64 record = INT64_MAX;
  i64 at(int a, int b, int c) {
    int q[] = {a, b, c};
    i64 z = 0;
    for (int r = 0; r < 3; r++) {
      z += values[r][q[r]] -
           ceiling(wide(slope[r]) * angle(q[r], q[(r + 1) % 3], q[(r + 2) % 3]),
                   A);
      auto h = p + stride * q[r], u = p + stride * q[(r + 1) % 3],
           v = p + stride * q[(r + 2) % 3];
      i64 s = u[0] * u[0] + v[0] * v[0];
      z -= ceiling(wide(h[2]) * s, den / 2);
      if (w && r == 0) {
        i64 t = s - h[0] * h[0];
        z -= ceiling(wide(h[3] + (t > 0)) * t, u[0] * v[0]);
      }
    }
    return z;
  }
  void box(int a, int b, int c, int n) {
    i64 m = INT64_MAX;
    for (int i : {0, n})
      for (int j : {0, n})
        for (int k : {0, n})
          m = min(m, at(a + i, b + j, c + k));
    record = min(record, m);
    i64 loss =
        ceiling(wide(M2) * ((3 - w) * 319 * 319 + w * 186 * 186) * n * n * S,
                8000000LL * G * G);
    if (n == 1 || m - loss >= record - tol) {
      least = min(least, m - loss);
      leaves++;
      return;
    }
    for (int i : {0, n / 2})
      for (int j : {0, n / 2})
        for (int k : {0, n / 2})
          box(a + i, b + j, c + k, n / 2);
  }
  i64 run(const int8_t *tag) {
    w = tag[0];
    assert(w == 0 || w == 1);
    for (int k = 0; k < 3; k++) {
      int r = tag[1 + k];
      assert(0 <= r && r < rows);
      slope[k] = labels[16 * r + 15];
      assert(-5 * A <= slope[k] && slope[k] <= 0);
      int start = (w && k == 0) ? G + 1 : 0;
      for (int i = start; i <= start + G; i++) {
        const i64 *d = p + stride * i;
        i64 u = d[1] + d[5];
        for (int j = 0; j < 3; j++) {
          int sign = tag[4 + 3 * k + j];
          if (!sign)
            continue;
          assert(abs(sign) <= (j ? 4 : 1));
          int number = j ? 5 + abs(sign) : 4;
          u += sign > 0 ? (-d[number] - 1) : d[number];
        }
        values[k][i] = u;
      }
    }
    box(w * (G + 1), 0, 0, G);
    assert(leaves > 0);
    return least;
  }
};
extern "C" void locate(const i64 *T, const i64 *V, const i64 *Y, const i64 *p,
                       const i64 *labels, const int8_t *cases, int nrows, int n,
                       int w, int C, i64 tol, int jobs, i64 *out) {
  assert(C > 0 && C < 5000 && tol > 0 && tol < S && jobs > 0 && jobs <= 64);
#pragma omp parallel for schedule(dynamic) num_threads(jobs)
  for (int i = 0; i < n; i++) {
    if (cases[13 * i] != w)
      continue;
    Local q;
    q.T = T;
    q.V = V;
    q.Y = Y;
    q.p = p;
    q.labels = labels;
    q.M2 = C;
    q.rows = nrows;
    q.tol = tol;
    out[i] = q.run(cases + 13 * i);
  }
}
