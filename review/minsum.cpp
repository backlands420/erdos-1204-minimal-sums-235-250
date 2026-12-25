// Independent exact solver for S(k): minimal sum of an admissible k-set of
// non-negative integers (Erdos problem #1204 computation, blind review).
//
// Reformulation (exact): S admissible and 0 in S  <=>  for every prime p <= k there is
// a residue r_p != 0 (mod p) with no element of S in class r_p.  Hence
//   S(k) = min over assignments (r_p)_{p<=k, r_p != 0} of
//          sum of the k smallest non-negative integers avoiding every class r_p mod p.
// (Primes p > k never need a class: k elements cannot cover p classes.)
//
// Search: depth-first branch and bound over partial assignments.  At a node with
// partial assignment A, P(A) = integers >= 0 avoiding the assigned classes.
// Every admissible set reachable below the node is a subset of P(A) of size k, so
//   LB0(A) = sum of k smallest elements of P(A)              (valid lower bound)
// If those k smallest elements are themselves admissible, they are an optimal
// solution for the whole subtree (leaf).  Otherwise some unassigned prime q has all its
// q classes hit by them; every completion must assign some r_q in {1..q-1}, so the
// children "r_q = r" partition the subtree.  For each such fully-hit q and each r
//   CB(q,r) = sum of k smallest elements of P(A) \ (r mod q)  (exact for the child,
//            computed incrementally; valid lower bound for the child subtree)
// and  LB(A) = max over fully-hit q of min_r CB(q,r)  is a valid node bound.
// Pruning: child pruned iff CB(q,r) >= incumbent; node pruned iff LB0 >= incumbent or
// some fully-hit q has all CB(q,r) >= incumbent.  Branching prime: the fully-hit q
// with the fewest surviving children (fail-first), ties -> larger min CB.
// Finite window [0,M): if fewer elements are available in the window than needed,
// the missing ones are bounded below by distinct integers >= floor, where floor = M
// (window exhausted) or last-listed-element+1 (list cap reached).  A leaf is only
// accepted if all k elements are explicitly in the window (else abort).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
#ifndef MW
#define MW 128
#endif
static const int M = MW * 64;

int K;
vector<int> pr;                 // primes 3..K (2 is pre-assigned r=1)
vector<vector<u64>> mask;       // mask[base[i]+r] : window bits with class r mod pr[i] cleared
vector<int> base_;
vector<vector<unsigned char>> modt; // modt[i][x] = x mod pr[i]
vector<int> assignedR;          // -1 if unassigned
ll inc;                         // incumbent (strict upper bound we try to beat)
vector<int> best;
ll nodes = 0, leaves = 0, improvements = 0;
int CAP;
int selRule = 0; // 0 = fail-first, 1 = smallest fully-hit prime (for cross-checks)
double t0;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Child { ll cb; int r; };

void dfs(int depth, const u64 *bits) {
    nodes++;
    if ((nodes & ((1LL << 24) - 1)) == 0) {
        fprintf(stderr, "[k=%d] nodes=%lld inc=%lld t=%.0fs\n", K, nodes, inc, now() - t0);
    }
    // extract survivors
    vector<int> L; L.reserve(CAP);
    bool capped = false;
    for (int w = 0; w < MW && !capped; w++) {
        u64 x = bits[w];
        while (x) {
            int b = __builtin_ctzll(x); x &= x - 1;
            L.push_back(w * 64 + b);
            if ((int)L.size() == CAP) { capped = true; break; }
        }
    }
    int n = L.size();
    ll floorv = capped ? (ll)L[n - 1] + 1 : (ll)M;
    if (n < K) {
        ll s = 0; for (int v : L) s += v;
        ll need = K - n; s += need * floorv + need * (need - 1) / 2;
        if (s >= inc) return;
        fprintf(stderr, "FATAL: window too small (n=%d < k=%d, bound %lld < inc %lld)\n", n, K, s, inc);
        exit(2);
    }
    ll B = 0; for (int i = 0; i < K; i++) B += L[i];
    if (B >= inc) return;
    int maxL = L[K - 1];

    int bestq = -1; int bestViable = INT_MAX; ll bestMin = -1;
    vector<Child> bestCh;
    vector<int> cnt; vector<ll> sm; vector<Child> ch;
    for (int i = 0; i < (int)pr.size(); i++) {
        if (assignedR[i] >= 0) continue;
        int q = pr[i];
        if (q > K) break;
        const unsigned char *md = modt[i].data();
        cnt.assign(q, 0); sm.assign(q, 0);
        for (int j = 0; j < K; j++) { int r = md[L[j]]; cnt[r]++; sm[r] += L[j]; }
        bool free_ = false;
        for (int r = 1; r < q; r++) if (cnt[r] == 0) { free_ = true; break; }
        if (free_) continue;
        // fully hit: child bounds
        ch.clear();
        ll mn = LLONG_MAX;
        for (int r = 1; r < q; r++) {
            ll s = B - sm[r];
            int need = cnt[r];
            int j = K;
            while (need > 0 && j < n) {
                if (md[L[j]] != r) { s += L[j]; need--; }
                j++;
            }
            if (need > 0) s += (ll)need * floorv + (ll)need * (need - 1) / 2;
            mn = min(mn, s);
            if (s < inc) ch.push_back({s, r});
        }
        int viable = ch.size();
        if (viable == 0) return; // node bound >= inc
        bool better;
        if (selRule == 0) better = (viable < bestViable) || (viable == bestViable && mn > bestMin);
        else better = (bestq < 0);
        if (better) { bestq = i; bestViable = viable; bestMin = mn; bestCh = ch; }
        if (selRule == 1 && false) break; // (selRule 1 still scans all primes for pruning)
    }
    if (bestq < 0) {
        // leaf: k smallest survivors admissible (all elements are explicit: L[K-1] < M)
        leaves++;
        (void)maxL;
        if (B < inc) {
            inc = B; best.assign(L.begin(), L.begin() + K); improvements++;
            fprintf(stderr, "[k=%d] new incumbent %lld at nodes=%lld t=%.1fs\n", K, inc, nodes, now() - t0);
        }
        return;
    }
    sort(bestCh.begin(), bestCh.end(), [](const Child &a, const Child &b) { return a.cb < b.cb || (a.cb == b.cb && a.r < b.r); });
    vector<u64> nb(MW);
    int q = pr[bestq];
    const u64 *mk0 = mask[base_[bestq]].data(); (void)mk0;
    for (auto &c : bestCh) {
        if (c.cb >= inc) break; // sorted: rest also >= inc
        const u64 *mk = mask[base_[bestq] + c.r].data();
        for (int w = 0; w < MW; w++) nb[w] = bits[w] & mk[w];
        assignedR[bestq] = c.r;
        dfs(depth + 1, nb.data());
        assignedR[bestq] = -1;
    }
    (void)q;
}

vector<int> greedy(int k) {
    // greedy admissible sequence: next term = least integer keeping the set admissible
    vector<int> S; vector<int> P;
    for (int p = 2; p <= 2000; p++) { bool ok = true; for (int d = 2; d * d <= p; d++) if (p % d == 0) { ok = false; break; } if (ok) P.push_back(p); }
    for (int x = 0; (int)S.size() < k; x++) {
        S.push_back(x);
        bool adm = true;
        for (int p : P) {
            if (p > (int)S.size()) break;
            vector<char> hit(p, 0); int h = 0;
            for (int v : S) if (!hit[v % p]) { hit[v % p] = 1; h++; }
            if (h == p) { adm = false; break; }
        }
        if (!adm) S.pop_back();
    }
    return S;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s k [initialUB(strict)] [selRule]\n", argv[0]); return 1; }
    K = atoi(argv[1]);
    vector<int> g = greedy(K);
    ll G = 0; for (int v : g) G += v;
    inc = G + 1; best = g; // greedy set is admissible with sum G; search for sum <= G ... we keep strictness:
    // we search for sets with sum < inc; start inc = G+1 so that a set of sum G is also found.
    if (argc >= 3 && atoll(argv[2]) > 0) inc = min(inc, atoll(argv[2]));
    if (argc >= 4) selRule = atoi(argv[3]);
    CAP = 3 * K + 64;
    for (int p = 3; p <= K; p++) { bool ok = true; for (int d = 2; d * d <= p; d++) if (p % d == 0) { ok = false; break; } if (ok) pr.push_back(p); }
    int tot = 0;
    for (int q : pr) { base_.push_back(tot); tot += q; }
    mask.assign(tot, vector<u64>(MW, ~0ULL));
    modt.assign(pr.size(), vector<unsigned char>(M));
    for (size_t i = 0; i < pr.size(); i++) {
        int q = pr[i];
        for (int x = 0; x < M; x++) {
            modt[i][x] = x % q;
            mask[base_[i] + x % q][x >> 6] &= ~(1ULL << (x & 63));
        }
    }
    assignedR.assign(pr.size(), -1);
    vector<u64> root(MW, 0);
    for (int x = 0; x < M; x += 2) root[x >> 6] |= 1ULL << (x & 63); // r_2 = 1 forced
    if (K == 1) { printf("k=1 S=0 witness: 0\n"); return 0; }
    t0 = now();
    ll startInc = inc;
    dfs(0, root.data());
    double el = now() - t0;
    ll S = 0; for (int v : best) S += v;
    bool found = (inc < startInc);
    printf("k=%d S=%lld greedyG=%lld startUB(strict)=%lld found_in_search=%d nodes=%lld leaves=%lld improvements=%lld time=%.2fs M=%d selRule=%d\n",
           K, S, G, startInc, (int)found, nodes, leaves, improvements, el, M, selRule);
    if (!found && startInc != G + 1) { printf("NOTE: no set with sum < %lld found; result not proven by this run\n", startInc); }
    printf("witness:");
    for (int v : best) printf(" %d", v);
    printf("\n");
    return 0;
}
