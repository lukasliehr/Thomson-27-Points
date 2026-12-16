#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
using namespace std;
using mask = uint32_t;
using List = array<uint64_t, 14>;
const int n = 27;
mask row[n];
unordered_map<mask, List> memo;
List countsets(mask set) {
  if (!set) {
    List q{};
    q[0] = 1;
    return q;
  }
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
  List q = countsets(rem);
  for (mask s = rem & row[i]; s; s &= s - 1) {
    auto r = countsets(rem ^ (1u << countr_zero(s)));
    for (int k = 1; k <= 13; ++k)
      q[k] += r[k - 1];
  }
  memo[set] = q;
  return q;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  ifstream f(argv[1]);
  int m;
  string str;
  int num = 0;
  while (f >> m >> str) {
    assert(m == n);
    int i = 0;
    fill(row, row + n, 0u);
    for (char c : str)
      if (c == ',')
        ++i;
      else {
        int j = c - 'a';
        assert(i < n && j >= 0 && j < n && i != j);
        row[i] |= 1u << j;
      }
    assert(i == n - 1);
    int blocked[27][27] = {};
    for (int j = 0; j < n; ++j) {
      assert(popcount(row[j]) == 5 || popcount(row[j]) == 6);
      for (int k = j + 1; k < n; ++k)
        if ((row[j] >> k) & 1) {
          mask h = row[j] & row[k];
          assert(popcount(h) == 2);
          int a = countr_zero(h), b = countr_zero(h & (h - 1));
          assert(((row[a] >> b) & 1) == 0);
          ++blocked[a][b];
        }
    }
    for (auto &a : blocked)
      for (int c : a)
        assert(c <= 1);
    memo.clear();
    auto q = countsets((1u << n) - 1);
    cout << num++;
    for (uint64_t x : q)
      cout << " " << x;
    cout << " " << memo.size() << "\n";
  }
  assert(num == 271);
}
