/* Apply the integer wedge interpolation to a fixed slope at each vertex. */
#include "../wedge/traverse.cpp"
#include <omp.h>
struct Local : Bound {
  int low[3]{0, 0, 0}, high[3]{2 * G + 2, 2 * G + 2, 2 * G + 2};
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
  // Every split needs just 19 new samples. The eight endpoints were
  // already computed by the caller. Each child receives its own eight
  // entries, in binary index order along the three axes.
  void box(int a, int b, int c, int n) {
    i64 corners[8];
    for (int q = 0; q < 8; q++)
      corners[q] =
          at(a + n * (q >> 2), b + n * ((q >> 1) & 1), c + n * (q & 1));
    visit_cell(a, b, c, n, corners);
  }
  void visit_cell(int a, int b, int c, int n, const i64 *corners) {
    // Discard only intervals with no interior overlap. The full
    // requested closed box is covered by the remaining closed cells.
    if (a + n <= low[0] || a >= high[0] || b + n <= low[1] || b >= high[1] ||
        c + n <= low[2] || c >= high[2])
      return;
    bool inside = a >= low[0] && a + n <= high[0] && b >= low[1] &&
                  b + n <= high[1] && c >= low[2] && c + n <= high[2];
    i64 m = *min_element(corners, corners + 8);
    if (inside)
      record = min(record, m);
    i64 loss =
        ceiling(wide(M2) * ((3 - w) * 319 * 319 + w * 186 * 186) * n * n * S,
                8000000LL * G * G);
    if (n == 1 || (inside && m - loss >= record - tol)) {
      least = min(least, m - loss);
      leaves++;
      return;
    }
    int h = n / 2;
    i64 grid[3][3][3];
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int k = 0; k < 3; k++) {
          if ((i | j | k) & 1)
            grid[i][j][k] = at(a + i * h, b + j * h, c + k * h);
          else
            grid[i][j][k] = corners[4 * (i / 2) + 2 * (j / 2) + k / 2];
        }
    for (int i = 0; i < 2; i++)
      for (int j = 0; j < 2; j++)
        for (int k = 0; k < 2; k++) {
          i64 child[8];
          for (int q = 0; q < 8; q++)
            child[q] = grid[i + (q >> 2)][j + ((q >> 1) & 1)][k + (q & 1)];
          visit_cell(a + i * h, b + j * h, c + k * h, h, child);
        }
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
