/* Weighted matching polynomials on induced subgraphs. */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using mask = uint32_t;
constexpr int n = 27;
mask row[n];
int w[n][n];
struct Poly {
  int a = 0;
  vector<uint64_t> v;
  int b() const { return a + int(v.size()); }
};
unordered_map<mask, Poly> memo;
const Poly &dist(mask set) {
  auto hit = memo.find(set);
  if (hit != memo.end())
    return hit->second;
  int i = countr_zero(set), deg = n;
  for (mask s = set; s; s &= s - 1) {
    int d = popcount(set & row[countr_zero(s)]);
    if (d < deg) {
      i = countr_zero(s);
      deg = d;
    }
  }
  mask rem = set ^ (1u << i);
  const Poly &r = dist(rem);
  if (!deg)
    return r;
  array<const Poly *, n> q;
  int a = r.a, b = r.b();
  for (mask s = rem & row[i]; s; s &= s - 1) {
    int j = countr_zero(s);
    q[j] = &dist(rem ^ (1u << j));
    a = min(a, q[j]->a + w[i][j]);
    b = max(b, q[j]->b() + w[i][j]);
  }
  auto &z = memo[set];
  z.a = a;
  z.v.resize(b - a);
  copy(r.v.begin(), r.v.end(), z.v.begin() + r.a - a);
  for (mask s = rem & row[i]; s; s &= s - 1) {
    int j = countr_zero(s), k = q[j]->a + w[i][j] - a;
    for (auto y : q[j]->v)
      z.v[k++] += y;
  }
  return z;
}
int main() {
  int id, c;
  while (cin >> id >> c) {
    fill(row, row + n, 0u);
    assert(abs(int64_t(c)) < 1000000);
    uint64_t small = (c > 0);
    for (int e = 0; e < 75; e++) {
      int i, j, v;
      cin >> i >> j >> v;
      assert(cin && 0 <= i && i < j && j < n && !(row[i] & (1u << j)) &&
             v >= -5000 && v <= 5000);
      row[i] |= 1u << j;
      row[j] |= 1u << i;
      w[i][j] = w[j][i] = v;
      small += (c + v > 0);
    }
    memo.clear();
    memo[0].v.push_back(1);
    const Poly &z = dist((1u << n) - 1);
    uint64_t pass = 0, total = 0;
    for (int k = z.a; k < z.b(); k++) {
      uint64_t s = z.v[k - z.a];
      total += s;
      if (k + c > 0)
        pass += s;
    }
    assert(total >= 76 && pass >= small);
    cout << id << " " << total - 76 << " " << pass - small << " " << memo.size()
         << " " << z.a + c << " " << z.b() + c - 1 << endl;
  }
  assert(cin.eof());
}
