#include "../corona/parent.hpp"
#include <omp.h>
#ifndef QSIZE
#error choose 1 to 5
#endif
constexpr int Q = QSIZE;
static_assert(Q >= 1 && Q <= 5);
using Cost = int64_t;
struct Test {
  Cost base[8], fee[4][16384];
};
vector<Test> all;
void costs(const char *path) {
  ifstream in(path);
  int n;
  in >> n;
  assert(in && 1 <= n && n <= 100);
  all.resize(n);
  for (auto &test : all) {
    for (auto &c : test.base) {
      in >> c;
      assert(in && -(1LL << 55) < c && c < (1LL << 55));
    }
    for (int h : {4, 5, 6, 7})
      for (int i = 0; i < 1 << (2 * h); i++) {
        auto &c = test.fee[h - 4][i];
        in >> c;
        assert(in &&
               (c == (1LL << 60) || (-(1LL << 55) < c && c < (1LL << 55))));
      }
  }
}
bool possible[4][3][7][3]{};
struct Rec {
  Parent p;
  vector<uint64_t> masks;
  int reqX[3]{}, reqY[3]{}, na = 0, nb = 0;
  bool noY[N]{};
  int x[N]{}, y[N]{}, word[N]{};
  int ring[N][N]{}, code[M][4]{};
  int row, ids[Q], max4 = 6, initial4 = 0;
  int xcap[N]{};
  long long total[7]{}, open[7]{};
  void init(const string &data, int id) {
    p.read(data);
    row = id;
    int pos = 0;
    for (int v = 0; v < N; v++) {
      int h = p.d[v];
      int lim[] = {4, 3, 1, 0};
      xcap[v] = lim[h - 4];
      int t = p.desc[v][1];
      if (h == 4 && t == 7) {
        assert(na < 3);
        reqX[na++] = v;
      }
      if (h == 7) {
        assert(nb < 3);
        reqY[nb++] = v;
      }
      if (h == 5 && t == 12)
        noY[v] = true;
      initial4 += h == 4;

      assert(h >= 4 && h <= 7);
      ++pos;
      for (int k = 0; k < h; k++) {
        int u = data[pos + k] - 'a', w = data[pos + (k + 1) % h] - 'a';
        assert(p.adj[u] >> w & 1);
        ring[v][u] = k;
      }
      pos += h;
    }
    assert(initial4 <= 3 && nb <= 2);
    max4 = 0;
    for (int u = 0; u <= 6; u++)
      for (int v = 0; v <= 2; v++)
        if (possible[initial4][nb][u][v])
          max4 = max(max4, u);

    for (int a = 0; a < M; a++) {
      auto [i, j, u, v, w] = p.E[a];
      auto ep = [&](int i, int j) {
        int h = p.d[i], k = ring[i][j];
        return (2 << (2 * k)) | (3 << (2 * ((k + h - 1) % h)));
      };
      auto tip = [&](int v) {
        int k = ring[v][i], l = ring[v][j], h = p.d[v];
        assert((k + 1) % h == l || (l + 1) % h == k);
        return 1 << (2 * ((k + 1) % h == l ? k : l));
      };
      code[a][0] = ep(i, j);
      code[a][1] = ep(j, i);
      code[a][2] = tip(u);
      code[a][3] = tip(v);
    }
  }
  bool excluded() const {
    for (auto &t : all) {
      Cost sum = t.base[Q];
      for (int i = 0; i < N; i++) {
        int h = p.d[i];
        assert(word[i] >= 0 && word[i] < (1 << (2 * h)));
        Cost v = t.fee[h - 4][word[i]];
        assert(v != (1LL << 60));
        sum += v;
      }
      if (sum > 0)
        return true;
    }
    return false;
  }
  void dfs(int first, int remaining, Mask used, int n4) {
    if (!remaining) {
      int sevens = 0;
      for (int i = 0; i < nb; i++) {
        int t = p.desc[reqY[i]][1], k = y[reqY[i]];
        if (!k)
          sevens++;
        if (!k && (Q >= 4 || t == 10))
          return;
        if (k < 2 && t == 10 && Q >= 5)
          return;
      }
      if (!possible[initial4][nb][n4][sevens])
        return;
      for (int i = 0; i < na; i++)
        if (!x[reqX[i]])
          return;
      for (int i = 0; i < 27; i++) {
        if (Q >= 5 && p.d[i] == 5 && x[i] > 2 && y[i] == 0)
          return;
        if (p.d[i] == 6 && p.desc[i][1] == 12 && (x[i] || y[i] > 1))
          return;
      }
      ++total[n4];
      if (!excluded()) {
        ++open[n4];
        uint64_t z = n4;
        for (int e : ids)
          z = z * 75 + e;
        assert(z < (1ULL << 44) && row >= 0 && row < (1 << 20));
        masks.push_back(z + (uint64_t(row) << 44));
      }
      return;
    }
    for (int a = first; a + remaining <= M; a++) {
      auto [i, j, u, v, w] = p.E[a];
      if (used & w)
        continue;
      int d = p.d[i] - y[i], e = p.d[j] - y[j];
      int b = n4 + (d == 5) + (e == 5);
      if (b > max4 || noY[i] || noY[j] || d <= 4 || e <= 4)
        continue;
      if (x[u] >= xcap[u] || x[v] >= xcap[v])
        continue;
      ++x[u];
      ++x[v];
      ++y[i];
      ++y[j];
      ids[Q - remaining] = a;
      auto flip = [&]() {
        word[i] ^= code[a][0];
        word[j] ^= code[a][1];
        word[u] ^= code[a][2];
        word[v] ^= code[a][3];
      };
      flip();
      dfs(a + 1, remaining - 1, used | w, b);
      flip();
      --x[u];
      --x[v];
      --y[i];
      --y[j];
    }
  }
};
int main(int argc, char **argv) {
  assert(argc == 5);
  ifstream f(argv[4]);
  int n3, n4, n5, n6, n7, q, p, a, b;
  while (f >> n3 >> n4 >> n5 >> n6 >> n7 >> q >> p >> a >> b) {
    assert(n3 == 0 && p == 0 && a >= 0 && a <= 3 && b >= 0 && b <= 2 &&
           n4 >= 0 && n4 <= 6 && n7 >= 0 && n7 <= 2);
    if (q == Q)
      possible[a][b][n4][n7] = true;
  }
  assert(f.eof());
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  costs(argv[2]);
  ifstream in(argv[1]);
  string code;
  vector<string> lines;
  while (getline(in, code))
    lines.push_back(code);
  assert(in.eof() && !lines.empty());
  int n = stoi(argv[3]);
  assert(n > 0 && n <= 64);
  long long total[7]{}, left[7]{};
  vector<vector<uint64_t>> output(lines.size());
  int done = 0;
  double start = omp_get_wtime();
#pragma omp parallel for schedule(dynamic) num_threads(n)
  for (int i = 0; i < int(lines.size()); i++) {
    Rec r;
    r.init(lines[i], i);
    r.dfs(0, Q, 0, r.initial4);
    output[i] = move(r.masks);
#pragma omp critical
    {
      if ((++done) % 1000 == 0 || done == 100 || done == 500)
        cerr << "tested " << done << " of " << lines.size() << " time "
             << omp_get_wtime() - start << endl;
      for (int j = 0; j < 7; j++) {
        total[j] += r.total[j];
        left[j] += r.open[j];
      }
    }
  }
  for (int j = 0; j < 7; j++)
    cerr << j << " " << total[j] << " " << left[j] << endl;
  for (auto &row : output)
    if (!row.empty())
      cout.write((char *)row.data(), row.size() * sizeof(uint64_t));
  cout.flush();
  assert(cout.good());
}
