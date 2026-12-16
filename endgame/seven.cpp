#include "../corona/parent.hpp"
#include <omp.h>
using Cost = int64_t;
struct Test {
  Cost base[8], fee[2][4096];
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
    for (int h : {5, 6})
      for (int i = 0; i < 1 << (2 * h); i++) {
        auto &c = test.fee[h - 5][i];
        in >> c;
        assert(in &&
               (c == (1LL << 60) || (-(1LL << 55) < c && c < (1LL << 55))));
      }
  }
}
struct Rec {
  Parent p;
  int x[N]{}, y[N]{}, word[N]{};
  int ring[N][N]{}, code[M][4]{};
  int row, ids[7];
  long long total[3]{}, open[3]{};
  void init(const string &data, int id) {
    p.read(data);
    row = id;
    int pos = 0;
    for (int v = 0; v < N; v++) {
      int h = p.d[v];
      assert(h == 5 || h == 6);
      ++pos;
      for (int k = 0; k < h; k++) {
        int u = data[pos + k] - 'a', w = data[pos + (k + 1) % h] - 'a';
        assert(p.adj[u] >> w & 1);
        ring[v][u] = k;
      }
      pos += h;
    }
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
      Cost sum = t.base[7];
      for (int i = 0; i < N; i++) {
        int h = p.d[i];
        assert(word[i] >= 0 && word[i] < (1 << (2 * h)));
        Cost v = t.fee[h - 5][word[i]];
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
      ++total[n4];
      if (n4 > 0 && !excluded()) {
        ++open[n4];
#pragma omp critical
        {
          cout << row << " " << n4;
          for (int e : ids)
            cout << " " << e;
          cout << "\n";
        }
      }
      return;
    }
    for (int a = first; a + remaining <= M; a++) {
      auto [i, j, u, v, w] = p.E[a];
      if (used & w)
        continue;
      int d = p.d[i] - y[i], e = p.d[j] - y[j];
      int b = n4 + (d == 5) + (e == 5);
      if (b > 2 || d <= 4 || e <= 4)
        continue;
      if (x[u] >= (p.d[u] == 6 ? 1 : 3) || x[v] >= (p.d[v] == 6 ? 1 : 3))
        continue;
      ++x[u];
      ++x[v];
      ++y[i];
      ++y[j];
      ids[7 - remaining] = a;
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
  assert(argc == 4);
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  costs(argv[2]);
  ifstream in(argv[1]);
  string code;
  vector<string> lines;
  while (getline(in, code))
    lines.push_back(code);
  assert(in.eof() && lines.size() == 271);
  int n = stoi(argv[3]);
  assert(n > 0 && n <= 64);
  long long total[3]{}, left[3]{};
#pragma omp parallel for schedule(dynamic) num_threads(n)
  for (int i = 0; i < int(lines.size()); i++) {
    Rec r;
    r.init(lines[i], i);
    r.dfs(0, 7, 0, 0);
#pragma omp critical
    {
      for (int j = 0; j < 3; j++) {
        total[j] += r.total[j];
        left[j] += r.open[j];
      }
    }
  }
  for (int j = 0; j < 3; j++)
    cerr << j << " " << total[j] << " " << left[j] << endl;
  cout.flush();
  assert(cout.good());
}
