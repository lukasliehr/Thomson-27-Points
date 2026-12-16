/* Evaluate every marked-vertex estimate on an actual matching. */
#include "../corona/parent.hpp"
#include <omp.h>
using Money = int64_t;
struct Invoice {
  int degree;
  Money base, face[11], v[2][4][8][4];
  Money score(const Parent &p, const int *x, const int *y, int i, int count,
              const int *ids) const {
    int h = p.d[i];
    assert(degree == h);
    int t = p.desc[i][1];
    Money s = base + h * (face[0] + face[3]) + t * face[6] +
              (50 - 2 * h - t) * face[9];
    auto near = [&](int j) { return int((p.adj[i] >> j) & 1); };
    for (int k = 0; k < count; k++) {
      auto [a, b, u, v, flag] = p.E[ids[k]];
      if (i == a || i == b)
        s += 2 * (face[2] - face[0]);
      else if (near(a) && near(b)) {
        assert(i == u || i == v);
        s += face[1] - face[0] + face[4] - face[3];
      } else if (near(a) || near(b)) {
        for (int j : {u, v})
          s += near(j) ? face[5] - face[3] : face[7] - face[6];
      } else {
        for (int j : {u, v})
          s += near(j) ? face[8] - face[6] : face[10] - face[9];
      }
    }
    for (int j = 0; j < N; j++)
      if (i != j) {
        Money u = v[1 - near(j)][p.d[j] - 4][x[j]][y[j]];
        assert(u != INT64_MIN);
        s += u;
      }
    return s;
  }
};
vector<Invoice> items[4];
void load(const char *path) {
  ifstream f(path);
  int m;
  f >> m;
  assert(f && m > 0 && m <= 100);
  auto get = [&](Money &v) {
    f >> v;
    assert(f && -(1LL << 55) < v && v < (1LL << 55));
  };
  while (m--) {
    Invoice u;
    f >> u.degree;
    assert(4 <= u.degree && u.degree <= 7);
    get(u.base);
    for (auto &v : u.face)
      get(v);
    for (auto &r : u.v)
      for (auto &s : r)
        for (auto &t : s)
          for (auto &v : t)
            v = INT64_MIN;
    int n;
    f >> n;
    assert(f && n > 0 && n <= 250);
    while (n--) {
      int g, d, x, y;
      f >> g >> d >> x >> y;
      assert(f && g >= 1 && g <= 2 && d >= 4 && d <= 7 && x >= 0 && x <= 7 &&
             y >= 0 && y <= 3);
      get(u.v[g - 1][d - 4][x][y]);
    }
    items[u.degree - 4].push_back(u);
  }
}
int main(int argc, char **argv) {
  assert(argc == 7);
  ifstream file(argv[1]);
  string t;
  vector<string> lines;
  while (getline(file, t))
    lines.push_back(t);
  assert(file.eof());
  load(argv[2]);
  int q = stoi(argv[3]), jobs = stoi(argv[4]);
  assert(1 <= q && q <= 5 && jobs >= 1 && jobs <= 64);
  ifstream in(argv[5], ios::binary | ios::ate);
  long long n = in.tellg();
  assert(n >= 0 && n % 8 == 0);
  in.seekg(0);
  vector<uint64_t> z(n / 8);
  assert(in.read((char *)z.data(), n));
  vector<uint8_t> states(z.size() * 28);
#pragma omp parallel num_threads(jobs)
  {
    Parent p;
    int old = -1;
#pragma omp for schedule(static)
    for (long long l = 0; l < (long long)z.size(); l++) {
      int row = z[l] >> 44;
      if (old != row) {
        p = Parent{};
        p.read(lines.at(row));
        old = row;
      }
      int x[N]{}, y[N]{}, ids[5];
      Mask used = 0;
      uint64_t r = z[l] & ((1ULL << 44) - 1);
      for (int j = 0; j < q; j++) {
        int e = ids[j] = r % 75;
        r /= 75;
        auto [a, b, c, d, w] = p.E[e];
        assert(!(used & w));
        used |= w;
        ++x[c];
        ++x[d];
        ++y[a];
        ++y[b];
      }
      auto out = &states[28 * l];
      for (int i = 0; i < N; i++) {
        assert(x[i] <= 4 && y[i] <= 3 && p.d[i] - y[i] >= 4);
        out[i + 1] = (p.d[i] - 4) * 32 + x[i] * 4 + y[i];
      }
      out[0] = 1;
      for (int h : {4, 7, 5, 6})
        for (int i = 0; i < N && out[0]; i++)
          if (p.d[i] == h) {
            for (auto &t : items[h - 4])
              if (t.score(p, x, y, i, q, ids) > 0) {
                out[0] = 0;
                break;
              }
          }
    }
  }
  ofstream dest(argv[6], ios::binary);
  dest.write((char *)states.data(), states.size());
  dest.close();
  assert(dest.good());
}
