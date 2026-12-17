#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using V = array<int, 4>;
using E = array<int, 2>;
vector<V> perm, parities[2], hist, pool;
vector<E> twin;
map<V, vector<int>> lookup;
int Q[10][10], T[10][10][10][10], mult[10];
void init() {
  V a = {0, 1, 2, 3};
  do {
    perm.push_back(a);
    int h = 0;
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < i; j++)
        h += a[i] < a[j];
    parities[h % 2].push_back(a);
  } while (next_permutation(a.begin(), a.end()));
  for (int i = 0; i < 4; i++)
    for (int j = i; j < 4; j++) {
      int n = twin.size();
      twin.push_back({i, j});
      mult[n] = i == j;
    }
  for (int x = 0; x < 10000; x++) {
    int i = x / 1000, j = x / 100 % 10, k = x / 10 % 10, l = x % 10;
    V p = {i, j, k, l}, cnt = {};
    if (is_sorted(p.begin(), p.end())) {
      for (int y : p)
        for (int z : twin[y])
          cnt[z]++;
      lookup[cnt].push_back(pool.size());
      pool.push_back(p);
      hist.push_back(cnt);
    }
    auto q = [](int a, int b, int c, int d) {
      return 1 + (b != a) + (c != a && c != b) + (d != a && d != b && d != c);
    };
    Q[i][j] = 2 * q(twin[i][0], twin[i][1], twin[j][0], twin[j][1]);
    // Allow either parity on any three endpoints or on all four.
    for (int mask : {7, 11, 13, 14, 15}) {
      int m[2] = {};
      for (int bits = 0; bits < 16; ++bits) {
        int parity = 0;
        for (int p = 0; p < 4; ++p)
          parity ^= (bits & mask) >> p & 1;
        m[parity] += q(twin[i][bits & 1], twin[j][(bits >> 1) & 1],
                       twin[k][(bits >> 2) & 1], twin[l][bits >> 3]);
      }
      T[i][j][k][l] = max(T[i][j][k][l], max(m[0], m[1]));
    }
  }
}
long long total, tested, failed;
int reorder(V p) {
  int n = 24;
  for (int i = 0; i < 4; i++) {
    int count = 1;
    for (int j = 0; j < i; j++)
      if (p[i] == p[j])
        count++;
    n /= count;
  }
  return n;
}
int check(V ids) {
  V a = pool[ids[0]], b = pool[ids[1]], c = pool[ids[2]], d = pool[ids[3]];
  // The witness family has 144 equally weighted tokens, 402 visits suffice.
  for (auto y : perm)
    for (auto z : perm)
      for (auto w : perm) {
        int score = 0;
        for (int i = 0; i < 4; i++) {
          int u = a[i], v = b[y[i]], r = c[z[i]], s = d[w[i]];
          score += Q[u][v] + Q[u][r] + Q[u][s] + Q[v][r] + Q[v][s] + Q[r][s];
        }
        for (auto &list : parities) {
          int t = score;
          for (auto p : list)
            t += T[a[p[0]]][b[y[p[1]]]][c[z[p[2]]]][d[w[p[3]]]];
          if (t >= 402)
            return 1;
        }
      }
  return 0;
}
int main() {
  init();
  for (auto &[a, pa] : lookup)
    for (auto &[b, pb] : lookup)
      if (a <= b)
        for (auto &[c, pc] : lookup)
          if (b <= c) {
            V d;
            for (int i = 0; i < 4; i++)
              d[i] = 8 - a[i] - b[i] - c[i];
            if (d < c || !lookup.count(d))
              continue;
            array<V, 4> m = {a, b, c, d};
            bool skip = false;
            int stab = 0;
            for (auto p : perm) {
              auto t = m;
              for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                  t[i][j] = m[i][p[j]];
              sort(t.begin(), t.end());
              if (t == m)
                stab++;
              if (t < m) {
                skip = true;
                break;
              }
            }
            if (skip)
              continue;
            for (int i : pa)
              for (int j : pb)
                if (a != b || i <= j)
                  for (int k : pc)
                    if (b != c || j <= k)
                      for (int l : lookup[d])
                        if (c != d || k <= l) {
                          V ids = {i, j, k, l};
                          tested++;
                          // Re-expand all headings. The 24/stab distinct color
                          // permutations apply to the histogram, before
                          // expanding the sorted pools.
                          long long weight = (24 / stab) * reorder(ids);
                          for (int h : ids) {
                            weight *= reorder(pool[h]);
                            for (int u : pool[h])
                              if (!mult[u])
                                weight *= 2;
                          }
                          total += weight;
                          if (!check(ids)) {
                            failed++;
                            for (int r : ids)
                              for (int x : pool[r])
                                for (int y : twin[x])
                                  printf("%d", y);
                            printf("\n");
                          }
                        }
          }
  fprintf(stderr, "tested %lld pending %lld labelled %lld\n", tested, failed,
          total);
  if (total != 99561092450391000LL || tested != 1617398 || failed != 4635)
    return 1;
}
