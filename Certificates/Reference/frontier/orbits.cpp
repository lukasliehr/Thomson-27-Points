/* Each reduction is witnessed by an actual relabeling of a fixed triangulation.
 */
#include "../corona/parent.hpp"
#include <omp.h>
#include <set>
using Map = array<uint8_t, M>;
struct Group {
  Parent p;
  vector<Map> perms;
  int index[N][N]{};
  void try_map(int a, int b, int c) {
    auto [i, j, k, x, mask] = p.E[0];
    if (p.d[i] != p.d[a] || p.d[j] != p.d[b] || p.d[k] != p.d[c])
      return;
    int f[N];
    fill(f, f + N, -1);
    f[i] = a;
    f[j] = b;
    f[k] = c;
    Word img = (1u << a) | (1u << b) | (1u << c);
    int size = 3, old;
    do {
      old = size;
      for (auto e : p.E) {
        if (f[e.i] < 0 || f[e.j] < 0)
          continue;
        int u = e.u, v = e.v;
        if (f[u] < 0)
          swap(u, v);
        if (f[u] < 0)
          continue;
        Word endpoints = p.adj[f[e.i]] & p.adj[f[e.j]];
        if (popcount(endpoints) != 2 || !(endpoints >> f[u] & 1))
          return;
        int t = countr_zero(endpoints ^ (1u << f[u]));
        if (f[v] >= 0) {
          if (f[v] != t)
            return;
        } else {
          if ((img >> t & 1) || p.d[v] != p.d[t])
            return;
          f[v] = t;
          img |= 1u << t;
          size++;
        }
      }
    } while (old != size);
    if (size != N)
      return;
    Word image = 0;
    for (int x : f) {
      assert(0 <= x && x < N && !(image >> x & 1));
      image |= 1u << x;
    }
    Map m;
    for (int e = 0; e < M; e++) {
      int u = f[p.E[e].i], v = f[p.E[e].j];
      if (!(p.adj[u] >> v & 1))
        return;
      m[e] = index[u][v];
      assert(m[e] < M);
    }
    perms.push_back(m);
  }
  void init(const string &code) {
    p.read(code);
    for (int i = 0; i < M; i++)
      index[p.E[i].i][p.E[i].j] = index[p.E[i].j][p.E[i].i] = i;
    for (auto e : p.E)
      for (int c : {e.u, e.v}) {
        try_map(e.i, e.j, c);
        try_map(e.j, e.i, c);
      }
    assert(!perms.empty());
  }
  uint64_t reduce(uint64_t z, int q) const {
    int edges[5];
    uint64_t t = z & ((1ULL << 44) - 1);
    for (int i = q - 1; i >= 0; i--) {
      edges[i] = t % 75;
      t /= 75;
    }
    for (int i = 1; i < q; i++)
      assert(edges[i] > edges[i - 1]);
    uint64_t best = z;
    for (auto &m : perms) {
      int a[5];
      for (int i = 0; i < q; i++)
        a[i] = m[edges[i]];
      sort(a, a + q);
      uint64_t r = t;
      for (int i = 0; i < q; i++)
        r = r * 75 + a[i];
      assert(r < (1ULL << 44));
      best = min(best, (z >> 44 << 44) | r);
    }
    return best;
  }
};
int main(int argc, char **argv) {
  assert(argc == 6);
  int q = stoi(argv[1]);
  int jobs = stoi(argv[2]);
  assert(1 <= q && q <= 5 && 1 <= jobs && jobs <= 64);
  ifstream f(argv[3]);
  vector<string> lines;
  string s;
  while (getline(f, s))
    lines.push_back(s);
  assert(f.eof());
  ifstream src(argv[4], ios::binary | ios::ate);
  long long n = src.tellg();
  assert(n >= 0 && n % 8 == 0);
  src.seekg(0);
  vector<uint64_t> rows(n / 8);
  assert(src.read((char *)rows.data(), n));
#pragma omp parallel num_threads(jobs)
  {
    int last = -1;
    Group g;
#pragma omp for schedule(static)
    for (long long i = 0; i < (long long)rows.size(); i++) {
      int row = rows[i] >> 44;
      if (row != last) {
        g = Group{};
        g.init(lines.at(row));
        last = row;
      }
      rows[i] = g.reduce(rows[i], q);
    }
  }
  sort(rows.begin(), rows.end());
  rows.erase(unique(rows.begin(), rows.end()), rows.end());
  ofstream dest(argv[5], ios::binary);
  dest.write((char *)rows.data(), rows.size() * 8);
  dest.close();
  assert(dest.good());
}
