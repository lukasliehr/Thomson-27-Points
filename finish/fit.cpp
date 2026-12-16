/* Optional numerical search. No result from this file certifies an inequality.
 */
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
constexpr int N = 27, P = 351;
static int bot[P], up[P];
extern "C" void clip(const int *a, const int *b) {
  copy(a, a + P, bot);
  copy(b, b + P, up);
}
struct Score {
  int n, d, r, nb, t; // edge grid, degree, rank, nonedge grid, triangle count
  struct Face {
    int v[3], e[3], sign[3];
  };
  vector<double> extra[4];
  int grade[P];
  int need[P]{};
  int mapij[N][N];
  vector<Face> face;
  struct Interval {
    vector<double> y;
  };
  Interval grids[6];
  vector<double> angles[4];
  double k0, aa, bb, cc, dd, mu[3];
  int mode;
  void setup(const int *idx, int num, int degree, int rank, int size, int ab,
             int mode0) {
    n = size;
    d = degree;
    r = rank;
    nb = ab;
    mode = mode0;
    face.clear();
    copy(idx, idx + P, grade);
    int labels = 0;
    for (int i = 0; i < N; ++i)
      for (int j = i + 1; j < N; ++j)
        mapij[i][j] = mapij[j][i] = labels++;
    int cnt[P] = {};
    for (int i = 0; i < N; ++i)
      for (int j = i + 1; j < N; ++j)
        if (grade[mapij[i][j]] >= 4)
          for (int k = j + 1; k < N; ++k)
            if (grade[mapij[i][k]] >= 4 && grade[mapij[j][k]] >= 4) {
              Face F = {{i, j, k},
                        {mapij[j][k], mapij[i][k], mapij[i][j]},
                        {0, 0, 0}};
              for (int l = 0; l < 3; ++l)
                F.sign[l] = (cnt[F.e[l]]++ == 0 ? 1 : -1);
              face.push_back(F);
            }
    fill(need, need + P, 0);
    for (int i = 0; i < 27; i++)
      for (int j = i + 1; j < 27; j++)
        if (grade[mapij[i][j]] >= 4) {
          int u = -1, v = -1;
          for (int k = 0; k < 27; k++)
            if (i != k && j != k && grade[mapij[i][k]] >= 4 &&
                grade[mapij[j][k]] >= 4) {
              if (u < 0)
                u = k;
              else
                v = k;
            }
          if (u < 0 || v < 0)
            abort();
          need[mapij[u][v]] |= grade[mapij[i][j]] == 5 ? 2 : 1;
        }
    for (int k = 0; k < 6; ++k) {
      auto &S = grids[k].y;
      int m = k >= 4 ? n : nb;
      S.resize((d + 2) * m);
      double lo = k == 4   ? .595
                  : k == 0 ? -1
                           : 2 * k * .595 * .595 / (1 + (k - 1) * .83122) - 1;
      double hi = k == 4 ? .83122 : k == 0 ? .29195 : k == 1 ? .5198 : .595;
      for (int q = 0; q < m; ++q) {
        double rho = sqrt(2 - 2 * hi) +
                     (sqrt(2 - 2 * lo) - sqrt(2 - 2 * hi)) * q / (m - 1);
        double t = 1 - rho * rho / 2;
        if (k == 4) {
          rho = .581 + (.9 - .581) * q / (m - 1);
          t = 1 - rho * rho / 2;
        }
        if (k == 5) {
          rho = .9 + (.186) * q / (m - 1);
          t = 1 - rho * rho / 2;
        }
        S[q] = 1 / rho;

        S[m + q] = t;
        for (int l = 2; l <= d; ++l)
          S[l * m + q] = ((2 * l - 1) * t * S[(l - 1) * m + q] -
                          (l - 1) * (l == 2 ? 1 : S[(l - 2) * m + q])) /
                         l;
        S[(d + 1) * m + q] = rho - .72;
      }
    }
    for (int slot = 0; slot < 4; slot++) {
      angles[slot].resize(4 * n * n * n);
      extra[slot].assign(8 * n * n * n, 0.);
      auto &T = grids[4].y;
      int h = 0;
      for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
          for (int k = 0; k < n; ++k, ++h) {
            double t[3] = {T[n + i], T[n + j], T[n + k]};
            int ix[3] = {i, j, k};
            if (slot)
              t[slot - 1] = grids[5].y[n + ix[slot - 1]];
            auto entry = [&](int i) -> double & {
              return extra[slot][n * n * n * i + h];
            };
            double y[3], u = 0;
            for (int m = 0; m < 3; m++)
              y[m] = 2 - 2 * t[m];
            for (int m = 0; m < 3; m++) {
              double v = y[m], sum = y[(m + 1) % 3] + y[(m + 2) % 3];
              if (m + 1 == slot) {
                double x = (sqrt(v) - .90) / .186;
                double w = 1 - pow(1 - x, 8);
                double a = aa + w * (cc - aa), b = bb + w * (dd - bb);
                double q = .96 + .72 * (sqrt(v) - .90);
                double z = 4 + q * q * (4 - v) - 8 * q + 2 * q * sum;
                double l = mu[0] * (1 - x) * (1 - x) + 2 * x * (1 - x) * mu[1] +
                           mu[2] * x * x;
                entry(1) = .5 * (1 - w);
                entry(2) = .5 * (1 - w) * (1.085 - z);
                entry(3) = .5 * w;
                entry(4) = .5 * w * (1.085 - z);
                double co =
                    -.5 * (sum - v) / sqrt(y[(m + 1) % 3] * y[(m + 2) % 3]);
                entry(5) = co * (1 - x) * (1 - x);
                entry(6) = co * 2 * x * (1 - x);
                entry(7) = co * x * x;
              } else if (v > .64) {
                double b =
                    slot ? 2 * max(0., 1.085 + v - .81 - 3 * .581 * .581) : 0.;
                entry(0) +=
                    50 * pow(sqrt(v) - .8, 2) * (1.085 + v - 2 * sum - b);
              }
            }
            angles[slot][3 * n * n * n + h] = .5 * u;
            for (int m = 0; m < 3; ++m) {
              double a = t[m], b = t[(m + 1) % 3], c = t[(m + 2) % 3];
              angles[slot][m * n * n * n + h] =
                  acos((a - b * c) / sqrt((1 - b * b) * (1 - c * c)));
            }
          }
    }
  }
  double val(const double *x, double *g, double tau, double tau2, double scale,
             double s2, double s3) {
    int L = d * r * N;
    vector<double> W(x, x + L), f(P * n), grad(P * n);
    const double *lambda = x + L, *trans = lambda + N;
    double *gl = g + L, *gt = gl + N;
    int LL = L + N + P * 2;
    fill(g, g + LL + 8, 0.);
    const double *ex = x + LL;
    double *gx = g + LL;
    k0 = ex[0];
    aa = ex[1];
    bb = ex[2];
    cc = ex[3];
    dd = ex[4];
    double cost = 287.302615034;
    for (int i = 0; i < N; i++) {
      cost -= 2 * M_PI * s2 * lambda[i];
      gl[i] = -2 * M_PI * s2;
      for (int l = 0; l < d; l++)
        W[(i * d + l) * r] *= scale;
    }
    for (int i = 0; i < L; ++i) {
      cost += W[i] * W[i];
      g[i] = 2 * W[i];
    }
    int q = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, q++) {
        bool edge = grade[q] >= 4;
        int m = edge ? n : nb;
        const double *A = grids[grade[q]].y.data();
        double tmp[2048], *H = edge ? &f[q * n] : tmp;
        copy(A, A + m, H);
        for (int l = 0; l < d; l++) {
          auto a = &W[(i * d + l) * r], b = &W[(j * d + l) * r];
          double z = 0;
          for (int u = 0; u < r; u++)
            z += a[u] * b[u];
          for (int u = 0; u < m; u++)
            H[u] -= 2 * z * A[(l + 1) * m + u];
        }
        if (!edge) {
          if (need[q]) {
            for (int u = 0; u < m; u++) {
              double p2 = 2 - 2 * A[m + u];
              double penalty = 0;
              if (need[q] & 1)
                penalty = max(0., k0 * (1.085 - p2));
              if (need[q] & 2)
                penalty = max(
                    {penalty, aa + bb * (1.085 - p2), cc + dd * (1.085 - p2)});
              H[u] -= penalty;
            }
          }
          double best = 1e30;
          for (int u = 0; u < m; u++)
            best = min(best, H[u]);
          double s = 0;
          for (int u = 0; u < m; u++) {
            H[u] = exp(max(-45., (best - H[u]) / tau));
            s += H[u];
          }
          cost -= best - tau * log(s);
          if (need[q]) {
            for (int u = 0; u < m; u++) {
              double dx = 1.085 - (2 - 2 * A[m + u]),
                     a0 = (need[q] & 1) ? k0 * dx : 0.;
              double a1 = (need[q] & 2) ? aa + bb * dx : 0.,
                     a2 = (need[q] & 2) ? cc + dd * dx : 0.;
              double a = max({0., a0, a1, a2});
              if (a <= 0)
                continue;
              double coef = H[u] / s;
              if (a == a0)
                gx[0] += coef * dx;
              else {
                int b = a == a1 ? 1 : 3;
                gx[b] += coef;
                gx[b + 1] += coef * dx;
              }
            }
          }
          for (int l = 0; l < d; l++) {
            double h = 0;
            for (int u = 0; u < m; u++)
              h += A[(l + 1) * m + u] * H[u];
            int a = (i * d + l) * r, b = (j * d + l) * r;
            for (int u = 0; u < r; u++) {
              g[a + u] += 2 * h / s * W[b + u];
              g[b + u] += 2 * h / s * W[a + u];
            }
          }
        }
      }
    int w = n * n * n;
    vector<double> tmp(w);
    double het[4][8] = {};
    for (int q = 0; q < 4; q++) {
      auto dst = angles[q].data() + 3 * w;
      fill(dst, dst + w, 0.);
      for (int l = 0; l < (q ? 8 : 1); l++) {
        const double *z = extra[q].data() + l * w;
        for (int i = 0; i < w; i++)
          dst[i] += ex[l] * z[i];
      }
    }
    auto V = [&](int e, int k) { return grids[grade[e]].y[(d + 1) * n + k]; };

    for (auto &t : face) {
      int slot = 0;
      for (int l = 0; l < 3; l++)
        if (grade[t.e[l]] == 5)
          slot = l + 1;
      double *al = angles[slot].data(), *be = al + w, *ga = be + w;
      double a[3][64];
      for (int l = 0; l < 3; l++)
        for (int i = 0; i < n; i++)
          a[l][i] = .5 * f[t.e[l] * n + i] +
                    s3 * t.sign[l] *
                        (trans[t.e[l]] + trans[P + t.e[l]] * V(t.e[l], i) * 6) *
                        V(t.e[l], i);
      for (int l = 0; l < 3; l++)
        for (int i = 0; i < n; i++)
          if (i * 32 < (n - 1) * bot[t.e[l]] || i * 32 > (n - 1) * up[t.e[l]])
            a[l][i] += 1.e3;
      double best = 1.e30;
      double a0 = s2 * lambda[t.v[0]], a1 = s2 * lambda[t.v[1]],
             a2 = s2 * lambda[t.v[2]];
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          double h = a[0][i] + a[1][j];
          int b = i * n * n + j * n;
          for (int k = 0; k < n; k++) {
            tmp[b + k] = ga[w + b + k] + h + a[2][k] - al[b + k] * a0 -
                         be[b + k] * a1 - ga[b + k] * a2;
            best = min(best, tmp[b + k]);
          }
        }
      double s = 0, g0 = 0, g1 = 0, g2 = 0;
      double z[3][64] = {};
      for (int i = 0; i < w; i++) {
        double h = exp(max(-43., (best - tmp[i]) / tau2));
        tmp[i] = h;
        s += h;
        g0 += h * al[i];
        g1 += h * be[i];
        g2 += h * ga[i];
      }
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          int b = i * n * n + j * n;
          double v = 0;
          for (int k = 0; k < n; k++) {
            v += tmp[b + k];
            z[2][k] += tmp[b + k];
          }
          z[0][i] += v;
          z[1][j] += v;
        }
      cost -= best - tau2 * log(s);
      for (int l = 0; l < (slot ? 8 : 1); l++) {
        const double *z = extra[slot].data() + l * w;
        double h = 0.;
        for (int i = 0; i < w; i++)
          h += tmp[i] * z[i];
        gx[l] -= h / s;
      }
      gl[t.v[0]] += s2 * g0 / s;
      gl[t.v[1]] += s2 * g1 / s;
      gl[t.v[2]] += s2 * g2 / s;
      for (int l = 0; l < 3; l++) {
        int e = t.e[l];
        double m1 = 0, m2 = 0;
        for (int i = 0; i < n; i++) {
          double u = z[l][i] / s;
          grad[e * n + i] += u;
          m1 += u * V(t.e[l], i);
          m2 += u * V(t.e[l], i) * V(t.e[l], i);
        }
        gt[e] -= s3 * t.sign[l] * m1;
        gt[e + P] -= s3 * t.sign[l] * 6 * m2;
      }
    }
    q = 0;

    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, q++)
        if (grade[q] >= 4) {
          auto &A = grids[grade[q]].y;
          for (int l = 0; l < d; l++) {
            double h = 0;
            for (int k = 0; k < n; k++)
              h += grad[q * n + k] * A[(l + 1) * n + k];
            int a = (i * d + l) * r, b = (j * d + l) * r;
            for (int k = 0; k < r; k++) {
              g[a + k] += h * W[b + k];
              g[b + k] += h * W[a + k];
            }
          }
        }
    for (int i = 0; i < N; i++)
      for (int l = 0; l < d; l++)
        g[(i * d + l) * r] *= scale;
    return cost;
  }
};
static Score master;
extern "C" int prepare(int *types, int d, int r, int n, int nb) {
  master.setup(types, 0, d, r, n, nb, 0);
  return master.face.size();
}
extern "C" double fit(double *x, double *g, double t, double t2, double sc,
                      double sc2, double sc3) {
  return master.val(x, g, t, t2, sc, sc2, sc3);
}
extern "C" void rate(double *c) {
  master.k0 = c[0];
  master.aa = c[1];
  master.bb = c[2];
  master.cc = c[3];
  master.dd = c[4];
  for (int i = 0; i < 3; i++)
    master.mu[i] = c[5 + i];
}
