#pragma once
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Word = uint32_t;
using Mask = uint64_t;
struct Edge {
  int i, j, u, v;
  Mask faces;
};
constexpr int N = 27, M = 75;
struct Parent {
  Word adj[N]{};
  int d[N]{};
  array<uint8_t, 6> desc[N]{};
  Edge E[M]{};
  void read(const string &code) {
    size_t off = 0;
    for (int i = 0; i < N; i++) {
      int h = d[i] = code.at(off++) - 'A';
      assert(h >= 4 && h <= 7);
      for (int k = 0; k < h; k++) {
        int t = code.at(off++) - 'a';
        assert(t >= 0 && t < N && t != i && !(adj[i] >> t & 1));
        adj[i] |= 1u << t;
      }
    }
    assert(off == 177 && off == code.size());
    int idx[N][N]{}, n = 0;
    for (int i = 0; i < N; i++) {
      desc[i][0] = d[i];
      for (Word J = adj[i]; J; J &= J - 1) {
        int j = countr_zero(J);
        assert(adj[j] >> i & 1);
        desc[i][1] += d[j] - 4;
        ++desc[i][d[j] - 2];
        if (i < j) {
          Word x = adj[i] & adj[j];
          assert(n < M && popcount(x) == 2);
          idx[i][j] = idx[j][i] = n;
          E[n++] = {i, j, countr_zero(x), countr_zero(x & (x - 1)), 0};
        }
      }
    }
    assert(n == M);
    n = 0;
    for (auto &e : E)
      for (int k : {e.u, e.v})
        if (k > e.j) {
          assert(n < 50);
          auto m = Mask(1) << n++;
          e.faces |= m;
          E[idx[e.i][k]].faces |= m;
          E[idx[e.j][k]].faces |= m;
        }
    assert(n == 50);
    for (auto e : E)
      assert(popcount(e.faces) == 2);
  }
};
