/* Integer verification. Ignore all search-side scores. */
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
#ifndef DEPTH
#define DEPTH 8
#endif
#ifndef RANK
#define RANK 8
#endif
#ifndef PIECES
#define PIECES 16
#endif
constexpr int n = 27, d = DEPTH, r = RANK, q = PIECES * (2 * d + 2),
              L = n * d * r, K = n * (n - 1) / 2;
constexpr int64_t S = 1LL << 17, B = 1LL << 25;
using Big = __int128;
using Row = array<int32_t, L + K + 51>;
using Labels = array<unsigned char, K>;
void check(bool v) {
  if (!v)
    throw runtime_error("invalid input");
}
Labels readgraph(const string &code, int mode) {
  int N = mode + n;
  uint32_t G[28]{};
  size_t pos = 0;
  for (int i = 0; i < N; ++i) {
    check(pos < code.size());
    int deg = code[pos++] - 'A';
    check(deg >= 3 && deg <= 10 && pos + deg <= code.size());
    for (int a = 0; a < deg; ++a) {
      int j = code[pos++] - 'a';
      check(j >= 0 && j < N && i != j && !(G[i] >> j & 1));
      G[i] |= 1u << j;
    }
  }
  check(pos == code.size());
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j)
      check(((G[i] >> j) ^ (G[j] >> i)) % 2 == 0);
  Labels out;
  int col = 0;
  for (int i = mode; i < N; ++i)
    for (int j = i + 1; j < N; ++j) {
      int k = popcount(G[i] & G[j] & ~uint32_t(mode));
      if (G[i] >> j & 1)
        out[col++] = 4;
      else
        out[col++] = min(k, 3);
    }
  return out;
}
alignas(64) int64_t T[18][d + 1][q];
static_assert(d <= 20 && r <= 16 && q < 16384);
unsigned char accept(const Labels &labels, const Row &F) {
  int64_t trace = 0;
  for (int j = 0; j < L; ++j) {
    int64_t v = F[j];
    if (v < -4 * S || v > 4 * S)
      return 0;
    trace += v * v;
  }
  Big constant = -Big(trace) * B;
  Big weights[K] = {};
  int id[n][n], nr = 0;
  for (int i = 0; i < n; ++i)
    for (int j = i + 1; j < n; ++j)
      id[i][j] = id[j][i] = nr++;
  int ei[75], ne = 0;
  for (int i = 0; i < n; ++i)
    for (int j = i + 1; j < n; ++j) {
      int e = id[i][j], k = labels[e];
      // lambda is an arbitrary affine slope, paid back at the affected spokes.
      Big slope = Big(F[L + e]) * S * S;
      int ct = 0, common[27];
      if (k < 4)
        for (int z = 0; z < n; ++z)
          if (z != i && z != j && labels[id[i][z]] == 4 &&
              labels[id[j][z]] == 4) {
            if (ct < 3) {
              weights[id[i][z]] += slope;
              weights[id[j][z]] += slope;
            }
            common[ct++] = z;
          }
      bool opposite = (ct == 2 && labels[id[common[0]][common[1]]] == 4);
      int last = k == 4 ? 1 : (opposite ? 2 : 2 * k);
      Big minimum = Big(1) << 95;
      int64_t zz[d];
      int64_t corr = 0, mag = S * S;
      for (int l = 0; l < d; l++) {
        int64_t z = 0;
        for (int a = 0; a < r; a++)
          z -= 2LL * int64_t(F[(i * d + l) * r + a]) * F[(j * d + l) * r + a];
        mag += abs(z);
        if (mag > INT64_MAX / (2 * B + 1))
          return 0;
        corr += min(z, int64_t(0));
        zz[l] = z;
      }
      for (int v = 0; v <= last; ++v) {
        const auto &U = T[k == 4 ? 16 + v : k * k + v];
        alignas(64) int64_t V[q];
        for (int a = 0; a < q; ++a)
          V[a] = S * S * U[0][a];
        for (int l = 0; l < d; l++)
          for (int a = 0; a < q; ++a)
            V[a] += zz[l] * U[l + 1][a];
        int64_t m = INT64_MAX;
        for (int a = 0; a < q; ++a)
          m = min(m, V[a]);
        Big price = Big(m) + corr;
        if (k == 4) {
          weights[e] += v ? price : -price;
          if (!v) {
            minimum = price;
            check(ne < 75);
            ei[ne++] = e;
          }
        } else
          minimum = min(minimum, price - v * slope);
      }
      constant += minimum;
    }
  check(ne == 75);
  auto test = [](Big v) {
    return v * 1000000000 > Big(287302615034LL) * S * S * B;
  };
  auto checkCosts = [&](Big origin) {
    Big w[75];
    for (int a = 0; a < 75; a++)
      w[a] = weights[ei[a]];
    partial_sort(w, w + 7, w + 75);
    unsigned char mask = 0;
    for (int a = 0; a < 7; a++) {
      origin += w[a];
      if (test(origin))
        mask |= 1u << a;
    }
    return mask;
  };
  unsigned char yes = checkCosts(constant);
  int f = 0;
  for (int i = 0; i < n; ++i)
    for (int j = i + 1; j < n; ++j)
      if (labels[id[i][j]] == 4)
        for (int k = j + 1; k < n; ++k)
          if (labels[id[i][k]] == 4 && labels[id[j][k]] == 4) {
            check(f < 50);
            Big u = Big(max(0, F[L + K + (f++)])) * S * S;
            constant -= u;
            weights[id[i][j]] += u;
            weights[id[i][k]] += u;
            weights[id[j][k]] += u;
          }
  check(f == 50);
  return yes | checkCosts(constant);
}
int main(int argc, char **argv) {
  // Encode unpadded graphs, or verify a matching list of proposed factors.
  check(argc == 8);
  int mode = atoi(argv[1]), workers = atoi(argv[2]);
  check((mode == 0) && workers >= 1 && workers <= 256);
  ifstream input(argv[3]);
  check(input.good());
  vector<Labels> puzzles;
  string s;
  while (getline(input, s)) {
    puzzles.push_back(readgraph(s, mode));
  }
  check(input.eof() && !puzzles.empty());
  if (string(argv[4]) == "labels") {
    ofstream out(argv[7], ios::binary);
    for (auto &z : puzzles)
      out.write((char *)z.data(), K);
    out.close();
    check(out.good());
    return 0;
  }
  check(string(argv[4]) == "verify");
  ifstream tbl(argv[5], ios::binary);
  tbl.read((char *)T, sizeof(T));
  check(tbl.good() && tbl.peek() == EOF);
  for (auto &A : T)
    for (auto &R : A)
      for (auto &v : R)
        check(v >= -2 * B && v <= 2 * B);
  ifstream proposals(argv[6], ios::binary);
  check(proposals.good());
  ofstream receipt(argv[7], ios::binary);
  check(receipt.good());
  const int batch = 512;
  vector<Row> F(batch);
  vector<unsigned char> good(batch);
  for (size_t st = 0; st < puzzles.size(); st += batch) {
    int m = min(size_t(batch), puzzles.size() - st);
    proposals.read((char *)F.data(), sizeof(Row) * m);
    check(proposals.good());
#pragma omp parallel for num_threads(workers) schedule(static)
    for (int i = 0; i < m; ++i)
      good[i] = accept(puzzles[st + i], F[i]);
    receipt.write((char *)good.data(), m);
  }
  check(proposals.peek() == EOF);
  receipt.close();
  check(receipt.good());
}
