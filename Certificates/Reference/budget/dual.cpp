/* Weighted matching polynomials on a cubic dual graph. */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using mask = uint64_t;
constexpr int n = 50;
constexpr int d = 13;
mask pt(int i) { return mask(1) << i; }
struct Poly {
  int a = 0;
  vector<uint64_t> v;
  int b() const { return a + int(v.size()); }
  void add(const Poly &r, int w) {
    if (r.v.empty())
      return;
    int l = r.a + w, h = r.b() + w;
    if (v.empty()) {
      v = r.v;
      a = l;
      return;
    }
    if (l < a) {
      v.insert(v.begin(), a - l, 0);
      a = l;
    }
    if (b() < h)
      v.resize(h - a);
    for (int q = 0; q < int(r.v.size()); q++)
      v[q + l - a] += r.v[q];
  }
};
using Dist = array<Poly, d + 1>;
struct Graph {
  mask row[n]{};
  int w[n][n]{};
  vector<int> order() {
    vector<int> perm;
    int best = 1000000000;
    for (int start = 0; start < n; start++) {
      mask seen = pt(start);
      vector<int> a{start};
      int score = 0;
      for (int j = 0; j < n; j++) {
        assert(j < int(a.size()));
        for (mask s = row[a[j]] & ~seen; s; s &= s - 1)
          a.push_back(countr_zero(s));
        seen |= row[a[j]];
        score += 1 << min(22, int(a.size()) - j);
      }
      assert(a.size() == n);
      if (score < best) {
        best = score;
        perm = a;
      }
    }
    return perm;
  }
  void process(int id, int c) {
    mask rem = pt(n) - 1;
    unordered_map<mask, Dist> A;
    A[0][0].v.push_back(1);
    size_t peak = 0;
    for (int i : order()) {
      rem ^= pt(i);
      unordered_map<mask, Dist> B;
      for (auto &[s, r] : A) {
        auto &z = B[s & rem];
        for (int a = 0; a <= d; a++)
          z[a].add(r[a], 0);
        if (!(s & pt(i)))
          for (mask x = rem & row[i] & ~s; x; x &= x - 1) {
            int j = countr_zero(x);
            auto &u = B[s | pt(j)];
            for (int a = 0; a < d; a++)
              u[a + 1].add(r[a], w[i][j]);
          }
      }
      peak = max(peak, B.size());
      A.swap(B);
    }
    assert(A.size() == 1 && A.begin()->first == 0);
    cout << id << " " << peak;
    for (auto &z : A.begin()->second) {
      uint64_t pass = 0, total = 0;
      for (int k = z.a; k < z.b(); k++) {
        uint64_t s = z.v[k - z.a];
        total += s;
        if (k + c > 0)
          pass += s;
      }
      cout << " " << total << " " << pass;
    }
    cout << endl;
  }
};
int main() {
  int id, c;
  while (cin >> id >> c) {
    Graph G;
    assert(abs(int64_t(c)) < 1000000);
    for (int e = 0; e < 75; e++) {
      int i, j, v;
      cin >> i >> j >> v;
      assert(cin && 0 <= i && i < j && j < n && !(G.row[i] & pt(j)) &&
             v >= -5000 && v <= 5000);
      G.row[i] |= pt(j);
      G.row[j] |= pt(i);
      G.w[i][j] = G.w[j][i] = v;
    }
    for (mask s : G.row)
      assert(popcount(s) == 3);
    G.process(id, c);
  }
  assert(cin.eof());
}
