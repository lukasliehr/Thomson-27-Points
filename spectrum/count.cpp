#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N = 27;
using Set = uint32_t;
using Entry = array<uint8_t, 20>;
int rank3[8][8][8];
Entry counts(const string &code, int a, int b, ostream &flag) {
  Set adj[N] = {};
  int d[N], cnt[8] = {};
  int p = 0;
  for (int i = 0; i < N; i++) {
    assert(p < code.size());
    d[i] = code[p++] - 'A';
    assert(d[i] >= 4 && d[i] <= 7);
    cnt[d[i]]++;
    for (int k = 0; k < d[i]; k++) {
      assert(p < code.size());
      int j = code[p++] - 'a';
      assert(j >= 0 && j < N && i != j && !(adj[i] >> j & 1));
      adj[i] |= (1u << j);
    }
  }
  assert(cnt[4] == a && cnt[7] == b && p == 177 && p == code.size());
  Entry r{};
  int seen = 0;
  for (int i = 0; i < N; i++)
    for (Set t = adj[i]; t; t &= t - 1) {
      int j = countr_zero(t);
      assert(adj[j] >> i & 1);
      if (i > j)
        continue;
      Set s = adj[i] & adj[j];
      assert(popcount(s) == 2);
      for (; s; s &= s - 1) {
        int k = countr_zero(s);
        if (k <= j)
          continue;
        int ds[3] = {d[i], d[j], d[k]};
        sort(ds, ds + 3);
        r[rank3[ds[0]][ds[1]][ds[2]]]++;
        seen++;
      }
    }
  assert(seen == 50);
  // t equals the number of hull faces with just one neighbor of i and two
  // remote vertices.
  constexpr int lower[] = {7, 6, 0, 7}, upper[] = {12, 15, 12, 10};
  bool ok = true;
  for (int i = 0; i < N; i++) {
    int t = 0;
    for (Set u = adj[i]; u; u &= u - 1)
      t += d[countr_zero(u)] - 4;
    if (t < lower[d[i] - 4] || t > upper[d[i] - 4])
      ok = false;
  }
  flag.put(ok ? 1 : 0);
  return r;
}
int main(int argc, char **argv) {
  assert(argc == 5);
  ofstream flag(argv[4], ios::binary);
  int a = argv[1][0] - '0', b = argv[1][1] - '0', r = 0;
  for (int i = 4; i <= 7; i++)
    for (int j = i; j <= 7; j++)
      for (int k = j; k <= 7; k++)
        rank3[i][j][k] = r++;
  assert(r == 20);
  ifstream f(argv[2]);
  ofstream o(argv[3], ios::binary);
  string s;
  int n = 0;
  while (getline(f, s)) {
    auto t = counts(s, a, b, flag);
    o.write((char *)t.data(), 20);
    n++;
  }
  assert(f.eof() && n);
  flag.close();
  assert(flag.good());
  o.close();
  assert(o.good());
  cout << argv[1] << " " << n << endl;
}
