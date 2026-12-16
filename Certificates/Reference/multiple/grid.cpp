#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
constexpr int N = 27, P = 351;
struct Score {
  int n, d, r, nb, t; // edge grid, degree, rank, nonedge grid, triangle count
  struct Face {
    int v[3], e[3], sign[3];
  };
  double H[P], V[P], refs[P], gains[50][3];
  double K[P][P];
  int grade[P];
  int mapij[N][N];
  vector<Face> face;
  struct Interval {
    vector<double> y;
  };
  Interval grids[6];
  vector<double> angles[4];
  double a0 = 0, b0 = 0;
  int tag[P] = {};
  double r0;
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
          if (r0 <= .9 && q == int(round((r0 - .581) / .319 * (m - 1))))
            rho = r0;
          t = 1 - rho * rho / 2;
        }
        if (k == 5) {
          rho = a0 + (b0 - a0) * q / (m - 1);
          if (r0 > .9 && q == int(round((r0 - a0) / (b0 - a0) * (m - 1))))
            rho = r0;
          t = 1 - rho * rho / 2;
        }
        S[q] = 1 / rho;
        S[m + q] = t;
        for (int l = 2; l <= d; ++l)
          S[l * m + q] = ((2 * l - 1) * t * S[(l - 1) * m + q] -
                          (l - 1) * (l == 2 ? 1 : S[(l - 2) * m + q])) /
                         l;
        S[(d + 1) * m + q] = rho - .725;
      }
    }
    for (int slot = 0; slot < 4; slot++) {
      angles[slot].resize(3 * n * n * n);
      auto &T = grids[4].y;
      int h = 0;
      for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
          for (int k = 0; k < n; ++k, ++h) {
            double t[3] = {T[n + i], T[n + j], T[n + k]};
            int ix[3] = {i, j, k};
            if (slot)
              t[slot - 1] = grids[5].y[n + ix[slot - 1]];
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
    int LL = L + N + P * 4;
    fill(g, g + LL, 0.);
    double cost = 287.302615034;
    double shift[P], gd[P] = {};
    double scaleM = .12;
    const double *mid = x + LL - P;
    for (int q = 0; q < P; q++) {
      double u = 0;
      for (int p = 0; p < P; p++)
        u += K[q][p] * mid[p];
      shift[q] = 2 * scaleM * u;
      cost += scaleM * mid[q] * shift[q] * .5;
    }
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
        for (int p = 0; p < m; p++) {
          double dt = A[m + p] - refs[q];
          H[p] += (this->H[q] + shift[q]) * dt + V[q] * dt * dt;
        }
        if (tag[q]) {
          int k = grade[q] == 5 ? int(round((r0 - a0) / (b0 - a0) * (m - 1)))
                                : int(round((r0 - .581) / .319 * (m - 1)));
          for (int u = 0; u < m; u++)
            if ((tag[q] == 1 && u > k) || (tag[q] == 2 && u < k))
              H[u] += 100;
        }
        if (!edge) {
          double best = 1e30;
          for (int u = 0; u < m; u++)
            best = min(best, H[u]);
          double s = 0;
          for (int u = 0; u < m; u++) {
            H[u] = exp(max(-45., (best - H[u]) / tau));
            s += H[u];
          }
          cost -= best - tau * log(s);
          for (int u = 0; u < m; u++)
            gd[q] += (A[m + u] - refs[q]) * H[u] / s;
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
    auto V = [&](int e, int k) { return grids[grade[e]].y[n + k] - refs[e]; };
    int faceid = 0;
    for (auto &t : face) {
      double *corr = gains[faceid++];
      int slot = 0;
      for (int l = 0; l < 3; l++)
        if (grade[t.e[l]] == 5)
          slot = l + 1;
      double *al = angles[slot].data(), *be = al + w, *ga = be + w;
      double a[3][64], de[3][64];
      for (int l = 0; l < 3; l++)
        for (int i = 0; i < n; ++i) {
          int e = t.e[l];
          double v = V(e, i);
          de[l][i] = v;
          a[l][i] = .5 * f[e * n + i] +
                    s3 * t.sign[l] *
                        (trans[e] +
                         6 * v * (trans[P + e] + 6 * v * trans[2 * P + e])) *
                        v;
        }
      double best = 1.e30;
      double a0 = s2 * lambda[t.v[0]], a1 = s2 * lambda[t.v[1]],
             a2 = s2 * lambda[t.v[2]];
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          double h = a[0][i] + a[1][j] + corr[2] * de[0][i] * de[1][j];
          double alpha = corr[0] * de[1][j] + corr[1] * de[0][i];
          int b = i * n * n + j * n;
          for (int k = 0; k < n; k++) {
            tmp[b + k] = h + a[2][k] + alpha * de[2][k] - al[b + k] * a0 -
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
      gl[t.v[0]] += s2 * g0 / s;
      gl[t.v[1]] += s2 * g1 / s;
      gl[t.v[2]] += s2 * g2 / s;
      for (int l = 0; l < 3; l++) {
        int e = t.e[l];
        double m1 = 0, m2 = 0, m3 = 0;
        for (int i = 0; i < n; i++) {
          double u = z[l][i] / s;
          grad[e * n + i] += u;
          m1 += u * V(t.e[l], i);
          m2 += u * V(t.e[l], i) * V(t.e[l], i);
          m3 += u * de[l][i] * de[l][i] * de[l][i];
        }
        gt[e] -= s3 * t.sign[l] * m1;
        gt[e + P] -= s3 * t.sign[l] * 6 * m2;
        gt[e + 2 * P] -= s3 * t.sign[l] * 36 * m3;
      }
    }
    q = 0;

    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, q++)
        if (grade[q] >= 4) {
          auto &A = grids[grade[q]].y;
          for (int u = 0; u < n; u++)
            gd[q] += .5 * (A[n + u] - refs[q]) * grad[q * n + u];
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
    for (int q = 0; q < P; q++) {
      double u = 0;
      for (int p = 0; p < P; p++)
        u += K[q][p] * gd[p];
      g[LL - P + q] = scaleM * (shift[q] - 2 * u);
    }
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

extern "C" void window(double t, int *a, double v, double w) {
  master.a0 = v;
  master.b0 = w;
  master.r0 = t;
  copy(a, a + P, master.tag);
}
extern "C" void price(const double *H, const double *V, const double *refs,
                      const double *cc) {
  copy(H, H + P, master.H);
  copy(V, V + P, master.V);
  copy(refs, refs + P, master.refs);
  for (int i = 0; i < 50; i++)
    for (int j = 0; j < 3; j++)
      master.gains[i][j] = cc[3 * i + j];
}
extern "C" void setK(double *A) {
  for (int i = 0; i < P; i++)
    copy(A + P * i, A + P * (i + 1), master.K[i]);
}
