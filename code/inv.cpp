// Exact graph invariants for connected graphs with 2 <= n <= 22, following graphcalc's definitions.
// stdin: one graph per line as "n m u1 v1 u2 v2 ..."; stdout: one CSV row per graph.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
using std::vector;
typedef uint32_t M;
static int n, m;
static M N[32], C[32], FULL;  // open and closed neighbourhoods
static inline int pc(M x) { return __builtin_popcount(x); }
static inline int lo(M x) { return __builtin_ctz(x); }
static inline M nextk(M x) { M c = x & -x, r = x + c; return (((r ^ x) >> 2) / c) | r; }

static bool connected(M S) {
    if (!S) return true;
    M seen = S & -S, front = seen;
    while (front) {
        M nx = 0;
        for (M f = front; f; f &= f - 1) nx |= N[lo(f)];
        front = nx & S & ~seen;
        seen |= front;
    }
    return seen == S;
}
// k-forcing closure: a blue vertex with 1..k white neighbours colours them all.
static M closure(M B, int k) {
    for (bool ch = true; ch && B != FULL;) {
        ch = false;
        for (M f = B; f; f &= f - 1) {
            M w = N[lo(f)] & ~B;
            if (w && pc(w) <= k) { B |= w; ch = true; }
        }
    }
    return B;
}
static M psd(M B) {
    for (bool ch = true; ch && B != FULL;) {
        ch = false;
        M rest = FULL & ~B;
        while (rest) {
            M comp = rest & -rest, front = comp;
            while (front) {
                M nx = 0;
                for (M f = front; f; f &= f - 1) nx |= N[lo(f)];
                front = nx & rest & ~comp;
                comp |= front;
            }
            rest &= ~comp;
            for (M f = B; f; f &= f - 1) {
                M w = N[lo(f)] & comp;
                if (w && !(w & (w - 1))) { B |= w; ch = true; break; }
            }
        }
    }
    return B;
}
// graph colouring (chromatic number) by DSATUR-style backtracking
static bool colour(const M *A, int k, M *cls, int used, M todo) {
    if (!todo) return true;
    int best = -1, bs = -1, bd = -1;
    for (M f = todo; f; f &= f - 1) {
        int v = lo(f), s = 0;
        for (int c = 0; c < used; c++) s += (cls[c] & A[v]) != 0;
        int d = pc(A[v] & todo);
        if (s > bs || (s == bs && d > bd)) { best = v; bs = s; bd = d; }
    }
    M b = M(1) << best;
    for (int c = 0; c < std::min(k, used + 1); c++) {
        if (cls[c] & A[best]) continue;
        cls[c] |= b;
        bool ok = colour(A, k, cls, std::max(used, c + 1), todo & ~b);
        cls[c] &= ~b;
        if (ok) return true;
    }
    return false;
}
static int chrom(const M *A) {
    M cls[32] = {0};
    for (int k = 1; k <= n; k++) if (colour(A, k, cls, 0, FULL)) return k;
    return n;
}
// burning: balls of radius T-1, T-2, ..., 0 must cover V
static M ball[32][32];
static bool burn(int r, M cov) {
    if (cov == FULL) return true;
    if (r < 0) return false;
    int need = n - pc(cov), room = 0;
    for (int q = r; q >= 0; q--) {
        int b = 0;
        for (int v = 0; v < n; v++) b = std::max(b, pc(ball[q][v] & ~cov));
        room += b;
        if (room >= need) break;
    }
    if (room < need) return false;
    for (int v = 0; v < n; v++)
        if ((ball[r][v] & ~cov) && burn(r - 1, cov | ball[r][v])) return true;
    return false;
}
// graphcalc k-rainbow: coloured set S, one colour each; every uncoloured vertex sees all k colours
static bool rb(int k, const vector<int> &vs, size_t i, M *cls, M S) {
    M out = FULL & ~S, assigned = 0;
    for (int c = 0; c < k; c++) assigned |= cls[c];
    for (M f = out; f; f &= f - 1) {
        int u = lo(f), missing = 0;
        for (int c = 0; c < k; c++) missing += !(cls[c] & N[u]);
        if (missing > pc(N[u] & S & ~assigned)) return false;
    }
    if (i == vs.size()) return true;
    for (int c = 0; c < k; c++) {
        cls[c] |= M(1) << vs[i];
        bool ok = rb(k, vs, i + 1, cls, S);
        cls[c] &= ~(M(1) << vs[i]);
        if (ok) return true;
        if (i == 0) break;  // colours are interchangeable
    }
    return false;
}
static int rainbow(int k) {
    for (int s = 1; s < n; s++)
        for (M S = (M(1) << s) - 1; S <= FULL; S = nextk(S)) {
            bool ok = true;
            for (M f = FULL & ~S; f && ok; f &= f - 1) ok = pc(N[lo(f)] & S) >= k;
            if (!ok) continue;
            vector<int> vs;
            for (M f = S; f; f &= f - 1) vs.push_back(lo(f));
            std::stable_sort(vs.begin(), vs.end(), [&](int a, int b) { return pc(N[a] & ~S) > pc(N[b] & ~S); });
            M cls[4] = {0};
            if (rb(k, vs, 0, cls, S)) return s;
        }
    return n;
}
// double Roman domination (labels 0/2/3 suffice), branch and bound
static int drbest;
static void dr(M A, M B, M banA, M banB, int cost) {
    if (cost >= drbest) return;
    int v = -1, opts = 1000;
    for (M f = FULL & ~(A | B); f; f &= f - 1) {
        int u = lo(f);
        if ((N[u] & A) || pc(N[u] & B) >= 2) continue;
        int o = pc(C[u] & ~banA) + pc(C[u] & ~banB);
        if (o < opts) { opts = o; v = u; }
    }
    if (v < 0) { drbest = cost; return; }
    if (cost + 1 >= drbest) return;
    // every solution extending (A,B) puts some w in N[v] into A or adds to B; try each once
    for (M f = C[v] & ~A & ~banA; f; f &= f - 1) {
        M w = f & -f;
        dr(A | w, B & ~w, banA, banB, cost + ((B & w) ? 1 : 3));
        banA |= w;
    }
    for (M f = C[v] & ~A & ~B & ~banB; f; f &= f - 1) {
        M w = f & -f;
        dr(A, B | w, banA, banB, cost + 2);
        banB |= w;
    }
}
static void jacobi(vector<vector<double>> a, vector<double> &ev) {
    for (int sw = 0; sw < 100; sw++) {
        double off = 0;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) off += a[i][j] * a[i][j];
        if (off < 1e-22) break;
        for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
            if (std::fabs(a[p][q]) < 1e-14) continue;
            double th = (a[q][q] - a[p][p]) / (2 * a[p][q]);
            double t = (th >= 0 ? 1 : -1) / (std::fabs(th) + std::sqrt(th * th + 1));
            double c = 1 / std::sqrt(t * t + 1), s = t * c;
            for (int k = 0; k < n; k++) { double x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
            for (int k = 0; k < n; k++) { double x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; }
        }
    }
    ev.clear();
    for (int i = 0; i < n; i++) ev.push_back(a[i][i]);
    std::sort(ev.begin(), ev.end());
}

int main() {
    puts("order,size,minimum_degree,maximum_degree,average_degree,slater,sub_total_domination_number,residue,"
         "annihilation_number,harmonic_index,radius,diameter,triameter,average_shortest_path_length,spectral_radius,"
         "smallest_adjacency_eigenvalue,second_largest_adjacency_eigenvalue,zero_adjacency_eigenvalues_count,"
         "largest_laplacian_eigenvalue,algebraic_connectivity,independence_number,clique_number,chromatic_number,"
         "vertex_clique_cover_number,vertex_cover_number,matching_number,edge_cover_number,min_maximal_matching_number,"
         "domination_number,independent_domination_number,total_domination_number,restrained_domination_number,"
         "outer_connected_domination_number,roman_domination_number,double_roman_domination_number,"
         "two_rainbow_domination_number,three_rainbow_domination_number,well_splitting_number,zero_forcing_number,"
         "connected_zero_forcing_number,total_zero_forcing_number,positive_semidefinite_zero_forcing_number,"
         "two_forcing_number,power_domination_number,burning_number,"
         "connected,tree,bipartite,cograph,claw_free,subcubic,cubic,eulerian,regular,triangle_free,chordal,K_4_free");
    while (scanf("%d %d", &n, &m) == 2) {
        for (int i = 0; i < n; i++) N[i] = 0;
        for (int i = 0, u, v; i < m; i++) { if (scanf("%d %d", &u, &v) != 2) return 1; N[u] |= M(1) << v; N[v] |= M(1) << u; }
        FULL = (M(1) << n) - 1;
        for (int i = 0; i < n; i++) C[i] = N[i] | (M(1) << i);
        if (n < 2 || n > 22 || !connected(FULL)) { fprintf(stderr, "bad graph n=%d\n", n); return 1; }

        // degree-sequence invariants
        vector<int> d;
        for (int i = 0; i < n; i++) d.push_back(pc(N[i]));
        std::sort(d.begin(), d.end());
        int dmin = d[0], dmax = d[n - 1];
        int sl = 0, st = 0, an = 0;
        for (int s = 0; sl + s < n; sl++) s += d[n - 1 - sl];
        for (int s = 0; s < n; st++) s += d[n - 1 - st];
        for (int s = 0; an < n && s + d[an] <= m; an++) s += d[an];
        vector<int> h = d;
        while (!h.empty() && h.back() > 0) {
            int k = h.back(); h.pop_back();
            for (int i = 0; i < k; i++) h[h.size() - 1 - i]--;
            std::sort(h.begin(), h.end());
        }
        int res = h.size();
        double harm = 0;
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (N[u] >> v & 1) harm += 2.0 / (pc(N[u]) + pc(N[v]));

        // distances
        int D[32][32];
        for (int s = 0; s < n; s++) {
            M seen = M(1) << s, front = seen;
            for (int r = 0; r < n; r++) {
                ball[r][s] = seen;
                for (M f = front; f; f &= f - 1) D[s][lo(f)] = r;
                M nx = 0;
                for (M f = front; f; f &= f - 1) nx |= N[lo(f)];
                front = nx & ~seen; seen |= front;
            }
        }
        int rad = 99, diam = 0, tri = 0; double dsum = 0;
        for (int u = 0; u < n; u++) {
            int e = 0;
            for (int v = 0; v < n; v++) { e = std::max(e, D[u][v]); dsum += D[u][v]; }
            rad = std::min(rad, e); diam = std::max(diam, e);
            for (int v = u; v < n; v++) for (int w = v; w < n; w++) tri = std::max(tri, D[u][v] + D[v][w] + D[u][w]);
        }
        if (n < 3) tri = 0;  // graphcalc takes distinct triples, so none exist when n = 2
        vector<vector<double>> a(n, vector<double>(n, 0)), L = a;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (N[u] >> v & 1) { a[u][v] = 1; L[u][v] = -1; }
        for (int u = 0; u < n; u++) L[u][u] = pc(N[u]);
        vector<double> ev, lev; jacobi(a, ev); jacobi(L, lev);
        int zeros = 0; for (double x : ev) zeros += std::fabs(x) < 1e-8;

        // one pass over all vertex subsets
        size_t T = size_t(1) << n;
        vector<M> op(T, 0); vector<char> ind(T, 1), pm(T, 0); vector<char> nu(T, 0);
        pm[0] = 1;
        int alpha = 0, omega = 1, gam = n, idom = n, gt = n, gr = n, goc = n, rom = 2 * n, mmm = n;
        for (size_t S = 1; S < T; S++) {
            int v = lo(S); M R = S & (S - 1);
            op[S] = op[R] | N[v];
            ind[S] = ind[R] && !(N[v] & R);
            int best = nu[R];
            for (M f = N[v] & R; f; f &= f - 1) {
                M Q = R & ~(f & -f);
                best = std::max(best, nu[Q] + 1);
                if (pm[Q]) pm[S] = 1;
            }
            nu[S] = best;
        }
        for (size_t S = 1; S < T; S++) {
            int k = pc(S); M cl = op[S] | S, out = FULL & ~M(S);
            if (ind[S]) alpha = std::max(alpha, k);
            rom = std::min(rom, 2 * k + n - pc(cl));
            if (op[S] == FULL) gt = std::min(gt, k);
            if (pm[S] && ind[out]) mmm = std::min(mmm, k / 2);
            if (cl == FULL) {
                gam = std::min(gam, k);
                if (ind[S]) idom = std::min(idom, k);
                if (k < gr && (op[out] & out) == out) gr = k;
                if (k < goc && connected(out)) goc = k;
            }
            bool clique = true;  // cheap check only when it could improve omega
            if (k > omega) {
                for (M f = S; f && clique; f &= f - 1) clique = (C[lo(f)] & S) == M(S);
                if (clique) omega = k;
            }
        }
        rom = std::min(rom, n);
        int match = nu[FULL];
        M Cm[32]; for (int i = 0; i < n; i++) Cm[i] = FULL & ~C[i];
        int chi = chrom(N), cover = chrom(Cm);

        // forcing numbers and well-splitting: search subsets by increasing size
        int z = -1, zc = -1, zt = -1, zp = -1, z2 = -1, pw = -1, ws = -1;
        {   // empty set splits only if n small enough
            if (n <= (n + 1) / 2) ws = 0;
        }
        for (int k = 1; k <= n && (z < 0 || zc < 0 || zt < 0 || zp < 0 || z2 < 0 || pw < 0 || ws < 0); k++)
            for (M S = (M(1) << k) - 1; S <= FULL; S = nextk(S)) {
                if (pw < 0 && closure(op[S] | S, 1) == FULL) pw = k;
                if (z2 < 0 && closure(S, 2) == FULL) z2 = k;
                if (zp < 0 && psd(S) == FULL) zp = k;
                bool wantT = zt < 0 && k >= 2 && (op[S] & S) == S;
                bool wantC = zc < 0 && connected(S);
                if ((z < 0 || wantT || wantC) && closure(S, 1) == FULL) {
                    if (z < 0) z = k;
                    if (wantT) zt = k;
                    if (wantC) zc = k;
                }
                if (ws < 0) {
                    M rest = FULL & ~S; int lim = (n - k + 1) / 2; bool ok = true;
                    while (rest && ok) {
                        M comp = rest & -rest, front = comp;
                        while (front) { M nx = op[front]; front = nx & rest & ~comp; comp |= front; }
                        ok = pc(comp) <= lim; rest &= ~comp;
                    }
                    if (ok) ws = k;
                }
            }
        int b = 1; while (!burn(b - 1, 0)) b++;
        int r2 = rainbow(2), r3 = rainbow(3);
        drbest = std::min(3 * gam, 2 * n) + 1; dr(0, 0, 0, 0, 0);

        printf("%d,%d,%d,%d,%.12g,%d,%d,%d,%d,%.12g,%d,%d,%d,%.12g,", n, m, dmin, dmax, 2.0 * m / n, sl, st, res, an, harm,
               rad, diam, tri, dsum / (n * (n - 1.0)));
        printf("%.12g,%.12g,%.12g,%d,%.12g,%.12g,", ev[n - 1], ev[0], ev[n - 2], zeros, lev[n - 1], lev[1]);
        printf("%d,%d,%d,%d,%d,%d,%d,%d,", alpha, omega, chi, cover, n - alpha, match, n - match, mmm);
        printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,", gam, idom, gt, gr, goc, rom, drbest, r2, r3);
        printf("%d,%d,%d,%d,%d,%d,%d,%d,", ws, z, zc, zt, zp, z2, pw, b);

        // class flags
        bool tree = m == n - 1, bip = true, cog = true, claw = true, eul = true, reg = dmin == dmax, k4 = true;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (D[0][u] % 2 == D[0][v] % 2 && (N[u] >> v & 1)) bip = false;
        for (size_t S = 1; S < T; S++) {
            int k = pc(S);
            if (k != 4) continue;
            int deg[4], i = 0, e = 0, mx = 0, mn = 4;
            for (M f = S; f; f &= f - 1) { deg[i] = pc(N[lo(f)] & S); e += deg[i]; mx = std::max(mx, deg[i]); mn = std::min(mn, deg[i]); i++; }
            if (e == 6 && mx == 2 && mn == 1) cog = false;   // induced P4
            if (e == 6 && mx == 3) claw = false;             // induced K_{1,3}
            if (e == 12) k4 = false;
        }
        for (int u = 0; u < n; u++) eul = eul && pc(N[u]) % 2 == 0;
        bool trif = omega < 3, chord = true;
        for (M left = FULL; left;) {  // remove simplicial vertices
            int s = -1;
            for (M f = left; f && s < 0; f &= f - 1) {
                int v = lo(f); M nb = N[v] & left; bool cq = true;
                for (M g = nb; g && cq; g &= g - 1) cq = (C[lo(g)] & nb) == nb;
                if (cq) s = v;
            }
            if (s < 0) { chord = false; break; }
            left &= ~(M(1) << s);
        }
        printf("1,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n", tree, bip, cog, claw, dmax <= 3, reg && dmin == 3, eul, reg, trif, chord, k4);
        fflush(stdout);
    }
}
