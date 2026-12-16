/* Signed per-face data. Each edge transfer is entered on its two faces with
 * opposite signs. */
#include "../corona/parent.hpp"
#include <map>
using Tri = array<int, 3>;
using Key = array<int8_t, 13>;
struct Layout {
  Parent p;
  int ends[75][2]{}, next[75][2][2]{};
  Tri idx[75][2]{}, v[50]{};
  void init(const string &code) {
    p.read(code);
    for (int e = 0; e < 75; e++) {
      auto [i, j, u, t, m] = p.E[e];
      for (int s = 0; s < 2; s++) {
        int f = ends[e][s] = countr_zero(m);
        m &= m - 1;
        Tri tri = {i, j, s ? t : u};
        sort(tri.begin(), tri.end());
        if (v[f][1])
          assert(v[f] == tri);
        v[f] = tri;
      }
    }
    // Face indices are assigned in order of increasing i<j, then increasing k.
    for (int e = 0; e < 75; e++) {
      auto [i, j, u, t, m] = p.E[e];
      for (int s = 0; s < 2; s++) {
        int f = ends[e][s];
        auto &z = idx[e][s];
        int pole = s ? t : u;
        int a = 0;
        for (int w : {pole, i, j}) {
          int q = find(v[f].begin(), v[f].end(), w) - v[f].begin();
          assert(q < 3);
          z[a++] = q;
        }
        for (int side = 0; side < 2; side++) {
          int end = side ? j : i, found = 0;
          for (auto b : p.E)
            if (min(end, pole) == b.i && max(end, pole) == b.j) {
              assert((b.faces >> f) & 1);
              found++;
              next[e][s][side] = countr_zero(b.faces ^ (1ULL << f));
            }
          assert(found == 1);
        }
      }
    }
  }
  void expand(uint64_t packed, const uint8_t *lab, int nlab,
              map<Key, int> &keys, ostream &os) {
    int long_side[50]{};
    int count = 0;
    for (int k = 0; k < 6; k++) {
      int e = packed % 75;
      packed /= 75;
      for (int s = 0; s < 2; s++) {
        auto &t = long_side[ends[e][s]];
        assert(t == 0);
        t = 1 + idx[e][s][0];
        count++;
      }
    }
    assert(count == 12);
    int8_t tr[50][3][3]{};
    for (int e = 0; e < 75; e++) {
      int f = ends[e][0], g = ends[e][1];
      int i = idx[e][0][0], j = idx[e][1][0];
      if (long_side[f] == i + 1) {
        assert(long_side[g] == j + 1);
        continue;
      }
      int d = (long_side[f] > 0) - (long_side[g] > 0);
      auto add = [&](int k, int value) {
        tr[f][i][k] = value;
        tr[g][j][k] = -value;
      };
      add(0, d); // +fee on the mixed side
      for (int b = 0; b < 2; b++) {
        int k = lab[b ? p.E[e].j : p.E[e].i] - (nlab - 2);
        if (k < 0)
          continue;
        assert(k < 2);
        int type = 0;
        if (d)
          type = -d * (1 + 2 * k);
        else if (!long_side[f]) {
          int near1 = long_side[next[e][0][b]] > 0,
              near2 = long_side[next[e][1][b]] > 0;
          type = (near1 - near2) * (2 + 2 * k);
        }
        add(1 + b, type);
      }
    }
    for (int f = 0; f < 50; f++) {
      int w = long_side[f];
      Key best{};
      best[0] = 10;
      Tri a = {0, 1, 2};
      do {
        if (w && w != 1 + a[0])
          continue;
        Key k{};
        k[0] = w != 0;
        for (int j = 0; j < 3; j++) {
          int i = a[j];
          k[1 + j] = lab[v[f][i]];
          assert(k[1 + j] >= 0 && k[1 + j] < nlab);
          auto z = tr[f][i];
          k[4 + j * 3] = z[0];
          k[5 + j * 3] = min(z[1], z[2]);
          k[6 + j * 3] = max(z[1], z[2]);
        }
        best = min(best, k);
      } while (next_permutation(a.begin(), a.end()));
      assert(best[0] == (w != 0));
      int id = keys.try_emplace(best, int(keys.size())).first->second;
      os.write((char *)&id, sizeof(int));
    }
  }
};
static_assert(sizeof(int) == 4);
int main(int argc, char **argv) {
  assert(argc == 6);
  ifstream f(argv[1]);
  vector<string> lines;
  string x;
  while (getline(f, x))
    lines.push_back(x);
  assert(f.eof());
  ifstream data(argv[2], ios::binary);
  int rows = stoi(argv[3]);
  assert(rows >= 3 && rows <= 30);
  ofstream s(argv[4], ios::binary), k(argv[5], ios::binary);
  int prior = -1;
  Layout layout;
  map<Key, int> ids;
  uint64_t z;
  uint8_t labels[27];
  int n = 0;
  while (data.read((char *)&z, 8)) {
    assert(data.read((char *)labels, 27));
    int row = z >> 44;
    if (prior != row) {
      layout = Layout{};
      layout.init(lines.at(row));
      prior = row;
    }
    layout.expand(z & ((1ULL << 44) - 1), labels, rows, ids, s);
    ++n;
  }
  assert(data.eof() && data.gcount() == 0);
  vector<Key> b(ids.size());
  for (auto &[x, i] : ids)
    b.at(i) = x;
  for (auto &q : b)
    k.write((char *)q.data(), 13);
  k.close();
  s.close();
  assert(k.good() && s.good());
}
