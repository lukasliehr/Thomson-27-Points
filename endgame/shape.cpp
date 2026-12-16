#include "layout.hpp"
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
    layout.visit(z & ((1ULL << 44) - 1), labels, rows, 6, [&](const Key &best) {
      int id = ids.try_emplace(best, int(ids.size())).first->second;
      s.write((char *)&id, sizeof(int));
    });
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
