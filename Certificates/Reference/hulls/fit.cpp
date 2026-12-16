/*
   Floating point oracle. Only the integer replay can exclude a cell.
*/
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <random>
#include <string>
#include <vector>
using namespace std;
#ifndef DEPTH
#define DEPTH 8
#endif
#ifndef RANK
#define RANK 8
#endif
static constexpr int N = 27, d = DEPTH, r = RANK, L0 = N * d * r,
                     L = L0 + 351 + 50 + 1, P = N * (N - 1) / 2;
constexpr double U = 287.302615034;
constexpr double initLegendre[] = {
    .58644, .50095, .41449, .329314, .247817, .172218, .10517, .04926, .001,
    .001,   .0221,  .023,   .0171,   .01,     .004,    .001,   .001};
constexpr int MAXG = 192;
struct alignas(64) Grid {
  double h[d + 1][MAXG];
  void fill(double lo, double hi, int n) {
    for (int j = 0; j < n; ++j) {
      double t = lo + (hi - lo) * j / (n - 1);
      h[0][j] = 1 / sqrt(2 - 2 * t);
      h[1][j] = t;
      for (int l = 2; l <= d; ++l)
        h[l][j] = ((2 * l - 1) * t * h[l - 1][j] -
                   (l - 1) * (l == 2 ? 1 : h[l - 2][j])) /
                  l;
    }
  }
};
struct alignas(64) Vec {
  double v[L];
  double &at(int i, int l, int k) { return v[(i * d + l) * r + k]; }
  double *p() { return v; }
  const double *p() const { return v; }
  double dot(const Vec &z) const {
    double y = 0;
    auto a = p(), b = z.p();
    for (int j = 0; j < L; ++j)
      y += a[j] * b[j];
    return y;
  }
  void add(double c, const Vec &z) {
    auto a = p();
    auto b = z.p();
    for (int i = 0; i < L; ++i)
      a[i] += c * b[i];
  }
  void scale(double c) {
    auto a = p();
    for (int i = 0; i < L; ++i)
      a[i] *= c;
  }
  void diff(const Vec &a, const Vec &b) {
    for (int i = 0; i < L; ++i)
      p()[i] = a.p()[i] - b.p()[i];
  }
};

template <int n>
inline double eval(const Grid &g, const double *z, double tau,
                   double *gradient) {
  alignas(64) double scores[n];
  for (int j = 0; j < n; ++j)
    scores[j] = g.h[0][j];
  for (int l = 0; l < d; ++l)
    for (int j = 0; j < n; ++j)
      scores[j] -= 2 * z[l] * g.h[l + 1][j];
  double m = 1e20;
  for (int j = 0; j < n; ++j)
    m = min(m, scores[j]);
  if (!gradient)
    return m;
  double total = 0;
  for (int j = 0; j < n; ++j) {
    // Limit exp() calls in the line search. Smooth minimum is a search
    // heuristic.
    double a = (m - scores[j]) / tau;
    scores[j] = exp(max(-39., a));
    total += scores[j];
  }
  for (int l = 0; l < d; ++l) {
    double t = 0.;
    for (int j = 0; j < n; ++j)
      t += scores[j] * g.h[l + 1][j];
    gradient[l] = 2 * t / total;
  }
  return m - tau * log(total);
}
constexpr int edges = 75;
struct Oracle {
  int T[P], ij[N][N], face[50][3], affected[P][12], cnt[P], nmax[P], nH, nL;
  Grid grid[5][7];
  double sc;
  void init(const unsigned char *typ, int n) {
    int e = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, e++) {
        ij[i][j] = ij[j][i] = e;
        T[e] = typ[e];
        cnt[e] = 0;
      }
    int p = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++)
        for (int k = j + 1; k < N; k++)
          if (T[ij[i][j]] == 4 && T[ij[i][k]] == 4 && T[ij[j][k]] == 4) {
            face[p][0] = ij[i][j];
            face[p][1] = ij[i][k];
            face[p][2] = ij[j][k];
            ++p;
          }
    if (p != 50)
      abort();
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++) {
        int id = ij[i][j];
        if (T[id] == 4)
          continue;
        int idx[10], nc = 0;
        for (int k = 0; k < N; k++)
          if (i != k && j != k && T[ij[i][k]] == 4 && T[ij[j][k]] == 4)
            idx[nc++] = k;
        if (nc > 2)
          nc = 3;
        // First two neighbors if there are two. In the nonadjacent case
        // four incident deletions must also be allowed.
        bool linked = (nc == 2 && T[ij[idx[0]][idx[1]]] == 4);
        for (int a = 0; a < nc; a++) {
          affected[id][cnt[id]++] = ij[i][idx[a]];
          affected[id][cnt[id]++] = ij[j][idx[a]];
        }
        nmax[id] = linked ? 2 : 2 * nc;
      }
    grid[4][0].fill(.595, .83122, n);
    grid[4][1].fill(.4112, .595, n);
    grid[0][0].fill(-1, .29195, n);
    for (int k = 1; k <= 3; k++)
      for (int v = 0; v <= 2 * k; v++) {
        int r = max(0, k - v);
        double h = 2 * k * .595 - v * (.595 - .4112);
        double lo = h * h / (2 * k * (1 + (k - 1) * .83122)) - 1;
        if (r)
          lo = max(lo, 2 * r * .595 * .595 / (1 + (r - 1) * .83122) - 1);
        int most = k - (v + 1) / 2;
        double hi = most == 0 ? .29195 : most == 1 ? .5198 : .595;
        if (k == 3)
          hi = v == 0 ? .4425 : .595;
        grid[k][v].fill(lo, hi, n);
      }
  }
  template <int n> double run(const Vec &x, Vec *g, double tau) {
    constexpr double s2 = .055, s3 = .07, s4 = .026;
    Vec w = x;
    for (int i = 0; i < N; i++)
      for (int k = 0; k < d; k++)
        w.at(i, k, 0) *= sc;
    double cost = U;
    for (int l = 0; l < L0; l++) {
      cost += w.p()[l] * w.p()[l];
      g->p()[l] = 2 * w.p()[l];
    }
    for (int l = L0; l < L; l++)
      g->p()[l] = 0;
    double add[P] = {}, der[P] = {}, price = max(0., x.p()[L - 1] * s4);
    cost += 7 * price;
    for (int e = 0; e < P; e++) {
      if (T[e] == 4) {
        add[e] += price;
        continue;
      }
      for (int l = 0; l < cnt[e]; l++)
        add[affected[e][l]] += s2 * x.p()[L0 + e];
    }
    for (int f = 0; f < 50; f++) {
      double a = max(0., x.p()[L0 + P + f] * s3);
      cost += a;
      for (int e : face[f])
        add[e] += a;
    }
    int e = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, e++) {
        double z[d], b[7][d], m[7];
        for (int k = 0; k < d; k++) {
          double a = 0;
          for (int u = 0; u < r; u++)
            a += w.at(i, k, u) * w.at(j, k, u);
          z[k] = a;
        }
        int t = T[e], last = t == 4 ? 1 : nmax[e];
        double low = 1e30;
        double q = t == 4 ? add[e] : -s2 * x.p()[L0 + e];
        for (int a = 0; a <= last; a++) {
          m[a] = eval<n>(grid[t][a], z, tau, b[a]) + a * q;
          low = min(low, m[a]);
        }
        double v = 0, g0 = 0;
        for (int a = 0; a <= last; a++) {
          m[a] = exp(max(-45., (low - m[a]) / tau));
          v += m[a];
          g0 += a * m[a];
        }
        cost += tau * log(v) - low;
        der[e] = g0 / v;
        if (t != 4)
          g->p()[L0 + e] = s2 * der[e];
        for (int k = 0; k < d; k++) {
          double a = 0;
          for (int l = 0; l <= last; l++)
            a += m[l] * b[l][k];
          a /= v;
          for (int u = 0; u < r; u++) {
            g->at(i, k, u) += a * w.at(j, k, u);
            g->at(j, k, u) += a * w.at(i, k, u);
          }
        }
      }
    double v = 7;
    for (int e = 0; e < P; e++) {
      if (T[e] == 4)
        v -= der[e];
      else
        for (int l = 0; l < cnt[e]; l++)
          g->p()[L0 + e] -= s2 * der[affected[e][l]];
    }
    g->p()[L - 1] = s4 * (price > 0 ? v : min(v, 0.));
    for (int f = 0; f < 50; f++) {
      double a = 1;
      for (int h : face[f])
        a -= der[h];
      g->p()[L0 + P + f] = s3 * (x.p()[L0 + P + f] > 0 ? a : min(a, 0.));
    }
    for (int i = 0; i < N; i++)
      for (int k = 0; k < d; k++)
        g->at(i, k, 0) *= sc;
    return cost;
  }
  static constexpr int mm = 6;
  Vec DX[mm], DG[mm];
  int evals = 0;
  template <int n> double minimize(Vec &x, double tau, int steps, double tol) {
    double alpha[mm], rho[mm];
    Vec g, ng, dir, trial;
    double f = run<n>(x, &g, tau), gscale = 0.1;
    int count = 0;
    for (int iter = 0; iter < steps; ++iter) {
      dir = g;
      dir.scale(-1);
      for (int i = count - 1; i >= max(0, count - mm); --i) {
        int k = i % mm;
        alpha[k] = rho[k] * DX[k].dot(dir);
        dir.add(-alpha[k], DG[k]);
      }
      dir.scale(gscale);
      for (int i = max(0, count - mm); i < count; ++i) {
        int k = i % mm;
        double beta = rho[k] * DG[k].dot(dir);
        dir.add(alpha[k] - beta, DX[k]);
      }
      double step = 1, fnew = 0, dot = g.dot(dir);
      if (dot > -1e-16)
        break;
      for (;;) {
        trial = x;
        trial.add(step, dir);
        fnew = run<n>(trial, &ng, tau);
        ++evals;
        if (fnew <= f + 1.e-4 * dot * step)
          break;
        double next = -.5 * dot * step * step / (fnew - f - dot * step);
        step = clamp(next, .1 * step, .5 * step);
        if (step < 1e-12)
          return f;
      }
      int k = count % mm;
      DX[k].diff(trial, x);
      DG[k].diff(ng, g);
      double prod = DX[k].dot(DG[k]);
      if (prod > 1e-16) {
        rho[k] = 1 / prod;
        gscale = prod / DG[k].dot(DG[k]);
        ++count;
      } else
        count = 0;
      f = fnew;
      g = ng;
      x = trial;
      if (f < -tol)
        break;
    }
    return f;
  }
};

int main(int argc, char **argv) {
  if (argc != 9)
    return 1;
  int budget = atoi(argv[1]);
  double scale = atof(argv[2]), randscale = atof(argv[3]), tol = atof(argv[4]);
  int jobs = atoi(argv[5]);
  int workers = atoi(argv[6]);
  if (!freopen(argv[7], "rb", stdin))
    return 2;
  FILE *out = fopen(argv[8], "wb");
  if (!out)
    return 3;
  mt19937 gen(42);
  normal_distribution<double> z;
  Vec init{};
  for (int i = 0; i < N; ++i)
    for (int l = 0; l < d; ++l)
      for (int k = 0; k < r; ++k)
        init.at(i, l, k) = k ? z(gen) * randscale : initLegendre[l] / scale;
  auto start = chrono::steady_clock::now();
  vector<unsigned char> data(jobs * P);
  size_t ns = fread(data.data(), P, jobs, stdin);
  if (int(ns) != jobs)
    return 4;
  for (auto u : data)
    if (u > 4)
      return 5;
  constexpr int batch = 512;
  vector<int32_t> result(batch * L);
  for (int base = 0; base < jobs; base += batch) {
    int m = min(jobs - base, batch);
#pragma omp parallel for num_threads(workers) schedule(dynamic, 2)
    for (int job = 0; job < m; ++job) {
      auto typ = data.data() + P * (job + base);
      Oracle A;
      A.sc = scale;
      Vec x = init;
      A.init(typ, 16);
      auto f = A.minimize<16>(x, .0007, budget / 4, tol);
      if (f >= -tol) {
        A.init(typ, 24);
        auto h = A.minimize<24>(x, .00010, budget / 4, tol);
        if (h >= -tol) {
          A.init(typ, 32);
          auto z = A.minimize<32>(x, .000022, budget / 4, tol);
          if (z >= -tol) {
            A.init(typ, 40);
            A.minimize<40>(x, .000009, budget / 4, tol);
          }
        }
      }
      for (int i = 0; i < N; i++)
        for (int l = 0; l < d; l++)
          x.at(i, l, 0) *= scale;
      for (int i = 0; i < L; ++i) {
        double v = x.p()[i];
        double w = i < L0 ? 131072. : 33554432. * (i < L0 + P ? .055 : .07);
        result[job * L + i] = int32_t(nearbyint(w * clamp(v, -3., 3.)));
      }
    }
    if (fwrite(result.data(), sizeof(int32_t) * L, m, out) != size_t(m))
      return 5;
  }
  if (fclose(out))
    return 6;
  double all =
      chrono::duration<double>(chrono::steady_clock::now() - start).count();
  fprintf(stderr, "%.4fs %.4fms/pass %d jobs x%d\n", all, all * 1.e3 / jobs,
          jobs, workers);
}
