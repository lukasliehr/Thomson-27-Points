/* Translate each retained matching into a multiset of triangle keys. */
#include "../endgame/layout.hpp"
#include <cstring>
#include <omp.h>
#include <unordered_map>
struct Hash {
  size_t operator()(const Key &k) const {
    uint64_t a, b;
    memcpy(&a, k.data(), 8);
    memcpy(&b, k.data() + 5, 8);
    return (a * 0x9e3779b97f4a7c15ULL) ^ (b * 0xbf58476d1ce4e5b9ULL);
  }
};
using Bucket = unordered_map<Key, uint16_t, Hash>;
using Row = array<uint16_t, 50>;
struct Graph : Layout {
  int delta[75][4]{};
  void setup(const string &code) {
    init(code);
    int ring[27][27]{}, pos = 0;
    for (int i = 0; i < 27; i++) {
      int h = p.d[i];
      pos++;
      for (int j = 0; j < h; j++) {
        int k = code[pos++] - 'a';
        ring[i][k] = j;
      }
    }
    for (int e = 0; e < 75; e++) {
      auto [i, j, u, v, w] = p.E[e];
      auto endpoint = [&](int a, int b) {
        int h = p.d[a], k = ring[a][b];
        return (2 << (2 * k)) | (3 << (2 * ((k + h - 1) % h)));
      };
      auto tip = [&](int a) {
        int h = p.d[a], k = ring[a][i], l = ring[a][j];
        assert((k + 1) % h == l || (l + 1) % h == k);
        return 1 << (2 * ((k + 1) % h == l ? k : l));
      };
      delta[e][0] = endpoint(i, j);
      delta[e][1] = endpoint(j, i);
      delta[e][2] = tip(u);
      delta[e][3] = tip(v);
    }
  }
};
int main(int argc, char **argv) {
  assert(argc == 10);
  ifstream f(argv[1]);
  string code;
  vector<string> lines;
  while (getline(f, code))
    lines.push_back(code);
  assert(f.eof() && lines.size() > 0);
  int q = stoi(argv[2]), nlab = stoi(argv[3]), jobs = stoi(argv[4]);
  assert(q >= 1 && q <= 5 && nlab >= 3 && nlab <= 30 && jobs >= 1 &&
         jobs <= 64);
  uint8_t label[4][16384];
  ifstream lut(argv[5], ios::binary);
  assert(lut.read((char *)label, sizeof(label)));
  int64_t phase[30];
  assert(lut.read((char *)phase, nlab * 8));
  for (int i = 0; i < nlab; i++)
    assert(abs(phase[i]) < (1LL << 55));
  ifstream src(argv[6], ios::binary | ios::ate);
  long long n = src.tellg();
  assert(n >= 0 && n % 8 == 0);
  n /= 8;
  src.seekg(0);
  vector<uint64_t> masks(n);
  assert(src.read((char *)masks.data(), 8 * n));
  vector<Bucket> keys(jobs);
  vector<int> thread(n);
  vector<Row> idx(n);
  vector<int64_t> sum(n);
#pragma omp parallel num_threads(jobs)
  {
    int id = omp_get_thread_num();
    Graph layout;
    int old = -1;
#pragma omp for schedule(static)
    for (long long i = 0; i < n; i++) {
      uint64_t z = masks[i];
      int v = z >> 44;
      if (old != v) {
        layout = Graph{};
        layout.setup(lines.at(v));
        old = v;
      }
      int words[27]{};
      uint64_t u = z & ((1ULL << 44) - 1);
      for (int j = 0; j < q; j++) {
        int e = u % 75;
        u /= 75;
        auto [a, b, c, d, w] = layout.p.E[e];
        int k = 0;
        for (int r : {a, b, c, d})
          words[r] |= layout.delta[e][k++];
      }
      uint8_t lab[27];
      for (int j = 0; j < 27; j++) {
        int h = layout.p.d[j];
        assert(words[j] >= 0 && words[j] < (1 << (2 * h)));
        lab[j] = label[h - 4][words[j]];
        assert(lab[j] < nlab);
        sum[i] += phase[lab[j]];
      }
      int j = 0;
      layout.visit(z & ((1ULL << 44) - 1), lab, nlab, q, [&](const Key &key) {
        assert(keys[id].size() < 65535 && j < 50);
        idx[i][j++] =
            keys[id].try_emplace(key, uint16_t(keys[id].size())).first->second;
      });
      assert(j == 50);
      thread[i] = id;
    }
  }
  map<Key, int> all;
  for (auto &d : keys)
    for (auto &[key, i] : d)
      all.emplace(key, 0);
  assert(all.size() < 65535);
  ofstream dest(argv[7], ios::binary);
  int k = 0;
  for (auto &[t, id] : all) {
    id = k++;
    dest.write((char *)t.data(), 13);
  }
  dest.close();
  assert(dest.good());
  vector<vector<uint16_t>> translate(jobs);
  for (int id = 0; id < jobs; id++) {
    translate[id].resize(keys[id].size());
    for (auto &[t, j] : keys[id])
      translate[id][j] = all.at(t);
  }
#pragma omp parallel for num_threads(jobs)
  for (long long i = 0; i < n; i++)
    for (auto &j : idx[i])
      j = translate[thread[i]][j];
  static_assert(sizeof(Row) == 100);
  ofstream table(argv[8], ios::binary), cost(argv[9], ios::binary);
  table.write((char *)idx.data(), 100 * n);
  cost.write((char *)sum.data(), 8 * n);
  table.close();
  cost.close();
  assert(table.good() && cost.good());
}
