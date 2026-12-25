// minsum4: exact branch and bound for S(k) with pairwise arc consistency.
//
// Same exact reformulation as minsum.cpp:
//   S(k) = min over (r_p)_{p<=k prime, r_p != 0 mod p} of the sum of the k smallest
//          non-negative integers avoiding every class r_p mod p.
// (0 in S forces r_p != 0; primes p > k impose nothing.)  Prime 2 is fixed to r_2 = 1.
//
// Node = partial assignment A; P(A) = survivors (integers >= 0 avoiding assigned classes).
// topK = k smallest elements of P(A), B = their sum.
// Bounds (all are exact minima of "sum of k smallest elements of a superset of every
// admissible set in the subtree", hence valid lower bounds):
//  (B0)  B  -- every set below the node is a k-subset of P(A).
//  (B1)  For an unassigned prime q all of whose classes are hit by topK ("fully hit"),
//        CB(q,r) = sum of k smallest of P(A) \ C(q,r)  bounds the subtree r_q = r.
//  (B2)  For two fully-hit primes q1 != q2,
//        PB(q1,r1,q2,r2) = sum of k smallest of P(A) \ (C(q1,r1) u C(q2,r2))
//        bounds every completion with r_q1 = r1 and r_q2 = r2.
//  Window [0,M): survivors are listed only below M; if a k-smallest computation needs
//  more elements than the window provides, each missing element is bounded below by
//  distinct integers M, M+1, ... (valid since they are distinct integers >= M).
//  A leaf is accepted only when its k elements are all explicitly listed (< M).
// Pruning (incumbent inc = best sum found so far, or user/greedy upper bound + 1;
// we only look for sums < inc):
//  - node pruned if B >= inc;
//  - domain D(q) of fully-hit q starts as {r in 1..q-1 : CB(q,r) < inc};
//  - arc consistency: r1 is removed from D(q1) if for some other fully-hit q2 there is no
//    r2 in D(q2) with PB(q1,r1,q2,r2) < inc.  (Sound: every completion assigns some r2,
//    values outside D(q2) already have PB >= CB(q2,r2) >= inc or were removed by the same
//    rule, by induction no completion < inc uses them.)  Iterated to a fixed point.
//  - node pruned if some domain becomes empty.
// Leaf: no unassigned prime is fully hit => topK is admissible, sum B (a witness).
// Branch: fully-hit prime with smallest domain (ties: larger min CB); children = domain
// values in increasing CB order; each child "r_q = r" partitions the subtree.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
#ifndef MW
#define MW 128
#endif
static const int M = MW * 64;
static const int MAXD = 64;
static const int MAXP = 64;   // max number of primes 3..k (k <= 300)

int K, NP;
vector<int> pr, base_;
vector<vector<u64>> mask;
vector<vector<unsigned char>> modt;
vector<int> assignedR;
ll inc;
vector<int> best;
int acMode = 0;
ll nodes = 0, leaves = 0, improvements = 0, acRemovals = 0, pbCalls = 0;
double t0;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Extras { // lazy list of survivors > t inside the window
    const u64 *bits; int *E; int n; int w; u64 cur;
    void init(const u64 *b, int *buf, int t) {
        bits = b; E = buf; n = 0;
        int s = t + 1; w = s >> 6;
        if (w >= MW) { w = MW; cur = 0; return; }
        cur = bits[w] & (((s & 63) == 0) ? ~0ULL : (~0ULL << (s & 63)));
    }
    inline bool get(int j) {
        while (n <= j) {
            while (!cur) { w++; if (w >= MW) { w = MW; return false; } cur = bits[w]; }
            int b = __builtin_ctzll(cur); cur &= cur - 1; E[n++] = w * 64 + b;
        }
        return true;
    }
};

struct FHP {            // a fully-hit prime at a node
    int i, q;
    int start[260];     // bucket offsets: elements of topK in class r are items[start[r]..start[r+1])
    ll csum[260];       // sum of topK elements in class r
    int items[1024];    // topK elements grouped by class (increasing within a class)
    int nd; int dr[260]; ll dcb[260]; char alive[260]; int nalive;
};

struct Frame {
    int L[1024];
    int Ebuf[M];
    u64 nb[MW];
    FHP F[MAXP];
    int nf;
};
static Frame *FR;
static int SUPP[MAXP * MAXP * 260]; // AC support pointers (used only inside one node, before recursion)

static inline ll pairBound(ll B, const FHP &a, int r1, const FHP &b, int r2, Extras &ex, ll limit) {
    pbCalls++;
    const unsigned char *ma = modt[a.i].data(), *mb = modt[b.i].data();
    int d = (a.start[r1 + 1] - a.start[r1]) + (b.start[r2 + 1] - b.start[r2]);
    ll sD = a.csum[r1] + b.csum[r2];
    for (int t = a.start[r1]; t < a.start[r1 + 1]; t++) { int x = a.items[t]; if (mb[x] == r2) { d--; sD -= x; } }
    ll s = B - sD;
    int j = 0;
    while (d > 0) {
        if (s >= limit) return s;           // early exit: s only grows
        if (!ex.get(j)) break;
        int x = ex.E[j++];
        if (ma[x] != r1 && mb[x] != r2) { s += x; d--; }
    }
    if (d > 0) s += (ll)d * M + (ll)d * (d - 1) / 2;
    return s;
}

void dfs(int depth, const u64 *bits) {
    nodes++;
    if ((nodes & ((1LL << 22) - 1)) == 0)
        fprintf(stderr, "[k=%d] nodes=%lld inc=%lld t=%.0fs\n", K, nodes, inc, now() - t0);
    Frame &fr = FR[depth];
    int *L = fr.L; int n = 0; ll B = 0;
    for (int w = 0; w < MW && n < K; w++) {
        u64 x = bits[w];
        while (x) { int b = __builtin_ctzll(x); x &= x - 1; int v = w * 64 + b; L[n++] = v; B += v; if (n == K) break; }
    }
    if (n < K) {
        ll need = K - n; ll s = B + need * M + need * (need - 1) / 2;
        if (s >= inc) return;
        fprintf(stderr, "FATAL: window too small (n=%d < k=%d, bound %lld < inc %lld)\n", n, K, s, inc);
        exit(2);
    }
    if (B >= inc) return;
    Extras ex; ex.init(bits, fr.Ebuf, L[K - 1]);

    // fully-hit primes, single-removal bounds CB
    int nf = 0;
    static int cnt[260];
    for (int i = 0; i < NP; i++) {
        if (assignedR[i] >= 0) continue;
        int q = pr[i];
        const unsigned char *md = modt[i].data();
        for (int r = 0; r < q; r++) cnt[r] = 0;
        for (int j = 0; j < K; j++) cnt[md[L[j]]]++;
        bool free_ = false;
        for (int r = 1; r < q; r++) if (cnt[r] == 0) { free_ = true; break; }
        if (free_) continue;
        FHP &f = fr.F[nf];
        f.i = i; f.q = q;
        f.start[0] = 0;
        for (int r = 0; r < q; r++) { f.start[r + 1] = f.start[r] + cnt[r]; f.csum[r] = 0; }
        static int pos[260];
        for (int r = 0; r < q; r++) pos[r] = f.start[r];
        for (int j = 0; j < K; j++) { int x = L[j]; int r = md[x]; f.items[pos[r]++] = x; f.csum[r] += x; }
        f.nd = 0; f.nalive = 0;
        for (int r = 1; r < q; r++) {
            ll s = B - f.csum[r]; int need = cnt[r]; int j = 0;
            while (need > 0) {
                if (s >= inc) break;
                if (!ex.get(j)) break;
                int x = ex.E[j++];
                if (md[x] != r) { s += x; need--; }
            }
            if (need > 0 && s < inc) s += (ll)need * M + (ll)need * (need - 1) / 2;
            if (s < inc) { f.dr[f.nd] = r; f.dcb[f.nd] = s; f.alive[f.nd] = 1; f.nd++; f.nalive++; }
        }
        if (f.nalive == 0) return;
        nf++;
    }
    fr.nf = nf;
    if (nf == 0) {
        leaves++;
        if (B < inc) {
            inc = B; best.assign(L, L + K); improvements++;
            fprintf(stderr, "[k=%d] new incumbent %lld at nodes=%lld t=%.1fs\n", K, inc, nodes, now() - t0);
        }
        return;
    }
    // sort domains by CB
    for (int a = 0; a < nf; a++) {
        FHP &f = fr.F[a];
        int idx[260]; for (int t = 0; t < f.nd; t++) idx[t] = t;
        sort(idx, idx + f.nd, [&](int x, int y) { return f.dcb[x] < f.dcb[y] || (f.dcb[x] == f.dcb[y] && f.dr[x] < f.dr[y]); });
        int r2[260]; ll c2[260];
        for (int t = 0; t < f.nd; t++) { r2[t] = f.dr[idx[t]]; c2[t] = f.dcb[idx[t]]; }
        for (int t = 0; t < f.nd; t++) { f.dr[t] = r2[t]; f.dcb[t] = c2[t]; }
    }
    // pairwise arc consistency to a fixed point (AC-3 style revise queue with
    // AC-2001 style support pointers: supp[a][t][b] = index u in D(b) of last support)
    if (nf >= 2 && acMode == 1) {
        // forward checking on the prime with the smallest domain only (single pass)
        int a = 0; for (int c = 1; c < nf; c++) if (fr.F[c].nalive < fr.F[a].nalive) a = c;
        FHP &fa = fr.F[a];
        for (int b = 0; b < nf; b++) {
            if (b == a) continue;
            FHP &fb = fr.F[b];
            for (int t = 0; t < fa.nd; t++) {
                if (!fa.alive[t]) continue;
                bool sup = false;
                for (int u = 0; u < fb.nd && !sup; u++) if (fb.alive[u] && pairBound(B, fa, fa.dr[t], fb, fb.dr[u], ex, inc) < inc) sup = true;
                if (!sup) { fa.alive[t] = 0; fa.nalive--; acRemovals++; if (fa.nalive == 0) return; }
            }
        }
    }
    if (nf >= 2 && acMode == 0) {
        // revise(a,b): remove from D(a) values with no support in D(b)
        static char inq[MAXP][MAXP];
        static int qa[MAXP * MAXP * 4], qb[MAXP * MAXP * 4];
        int qh = 0, qt = 0;
        // supports: per-frame storage
        int *sp = SUPP; // index (a*MAXP + b)*260 + t
        for (int a = 0; a < nf; a++) for (int b = 0; b < nf; b++) if (a != b) {
            inq[a][b] = 1; qa[qt] = a; qb[qt] = b; qt++;
            for (int t = 0; t < fr.F[a].nd; t++) sp[(a * MAXP + b) * 260 + t] = 0;
        }
        const int QN = MAXP * MAXP * 4;
        int pending = qt;
        while (pending > 0) {
            int a = qa[qh], b = qb[qh]; qh = (qh + 1) % QN; pending--;
            inq[a][b] = 0;
            FHP &fa = fr.F[a]; FHP &fb = fr.F[b];
            bool removed = false;
            for (int t = 0; t < fa.nd; t++) {
                if (!fa.alive[t]) continue;
                int *spp = &sp[(a * MAXP + b) * 260 + t];
                int u = *spp; bool sup = false;
                for (; u < fb.nd; u++) {
                    if (!fb.alive[u]) continue;
                    if (pairBound(B, fa, fa.dr[t], fb, fb.dr[u], ex, inc) < inc) { sup = true; break; }
                }
                if (sup) { *spp = u; continue; }
                // supports before the cached pointer were already refuted (PB >= inc;
                // inc only decreases, so they stay refuted)
                fa.alive[t] = 0; fa.nalive--; removed = true; acRemovals++;
                if (fa.nalive == 0) return;
            }
            if (removed) {
                for (int c = 0; c < nf; c++) if (c != a && !inq[c][a]) {
                    inq[c][a] = 1; qa[(qh + pending) % QN] = c; qb[(qh + pending) % QN] = a; pending++;
                }
            }
        }
    }
    // choose branching prime
    int bi = -1; int bsz = INT_MAX; ll bmn = -1;
    for (int a = 0; a < nf; a++) {
        FHP &f = fr.F[a];
        ll mn = LLONG_MAX; for (int t = 0; t < f.nd; t++) if (f.alive[t]) { mn = f.dcb[t]; break; }
        if (f.nalive < bsz || (f.nalive == bsz && mn > bmn)) { bi = a; bsz = f.nalive; bmn = mn; }
    }
    FHP &f = fr.F[bi];
    int pi = f.i;
    u64 *nb = fr.nb;
    for (int t = 0; t < f.nd; t++) {
        if (!f.alive[t]) continue;
        if (f.dcb[t] >= inc) break; // sorted by CB
        const u64 *mk = mask[base_[pi] + f.dr[t]].data();
        for (int w = 0; w < MW; w++) nb[w] = bits[w] & mk[w];
        assignedR[pi] = f.dr[t];
        dfs(depth + 1, nb);
        assignedR[pi] = -1;
    }
}

vector<int> greedy(int k) {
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
    if (argc < 2) { fprintf(stderr, "usage: %s k [initialUB(strict)]\n", argv[0]); return 1; }
    K = atoi(argv[1]);
    if (K < 2 || K > 1000) { printf("k=%d S=0\nwitness: 0\n", K); return 0; }
    vector<int> g = greedy(K);
    ll G = 0; for (int v : g) G += v;
    inc = G + 1; best = g;
    if (argc >= 3 && atoll(argv[2]) > 0) inc = min(inc, atoll(argv[2]));
    if (getenv("ACMODE")) acMode = atoi(getenv("ACMODE"));
    for (int p = 3; p <= K; p++) { bool ok = true; for (int d = 2; d * d <= p; d++) if (p % d == 0) { ok = false; break; } if (ok) pr.push_back(p); }
    NP = pr.size();
    if (NP == 0) { printf("k=%d S=%d\nwitness: 0 2\n", K, 2); return 0; }
    if (NP > MAXP || pr.back() >= 259) { fprintf(stderr, "k too large for static sizes\n"); return 1; }
    int tot = 0; for (int q : pr) { base_.push_back(tot); tot += q; }
    mask.assign(tot, vector<u64>(MW, ~0ULL));
    modt.assign(NP, vector<unsigned char>(M));
    for (int i = 0; i < NP; i++) {
        int q = pr[i];
        for (int x = 0; x < M; x++) { modt[i][x] = x % q; mask[base_[i] + x % q][x >> 6] &= ~(1ULL << (x & 63)); }
    }
    assignedR.assign(NP, -1);
    FR = new Frame[MAXD];
    static u64 root[MW];
    for (int x = 0; x < M; x += 2) root[x >> 6] |= 1ULL << (x & 63); // r_2 = 1 (0 in S)
    t0 = now();
    ll startInc = inc;
    dfs(0, root);
    double el = now() - t0;
    ll S = 0; for (int v : best) S += v;
    bool found = (inc < startInc);
    printf("k=%d S=%lld greedyG=%lld startUB(strict)=%lld found_in_search=%d nodes=%lld leaves=%lld improvements=%lld acRemovals=%lld pairBounds=%lld time=%.2fs M=%d\n",
           K, S, G, startInc, (int)found, nodes, leaves, improvements, acRemovals, pbCalls, el, M);
    if (!found && startInc != G + 1) printf("NOTE: no set with sum < %lld found; result not proven by this run\n", startInc);
    printf("witness:");
    for (int v : best) printf(" %d", v);
    printf("\n");
    return 0;
}
