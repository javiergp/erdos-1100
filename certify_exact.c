/*
 * certify_exact.c — Zero-Float Exact Integer Certifier for Erdős Problem #1100
 *
 * Certifies with 100% exact integer (__int128 / int64_t) arithmetic:
 *   1. Exact chamber counts of the subset-sum arrangement H_k in the Weyl cone
 *      W_k = {0 < w_1 < ... < w_k} for k = 1..6 (matching OEIS A009997:
 *      1, 1, 2, 14, 516, 124187) and exact values:
 *        g(1)=1, g(2)=2, g(3)=4, g(4)=7, g(5)=13, g(6)=22.
 *      - Every discovered chamber is certified FEASIBLE by an explicit positive
 *        integer weight vector W in Z^k whose exact subset sums sort strictly
 *        to the chamber's permutation with zero ties.
 *      - Every rejected wall flip is certified INFEASIBLE by an explicit exact
 *        integer Farkas certificate lambda in Z_{>=0}^m \ {0} satisfying
 *        lambda^T C = 0 in exact __int128 arithmetic.
 *   2. Exact value g(7) = 38:
 *      - Lower bound: exact integer verification of W = [28,44,56,90,110,124,133]
 *        (zero ties, tau_perp = 38).
 *      - Upper bound g(7) <= 38: exhaustive branch-and-bound over all 124,187
 *        certified k=6 parent chambers using the Palindromic Half-Merge Lemma,
 *        monotonicity w_7 > w_6, and exact integer Farkas certificates for
 *        EVERY LP-pruned branch (at depths s = 28, 44, 54, and leaves s = 64).
 *   3. Built-in positive and negative controls (always executed):
 *      - Lowering the k=7 target from 39 to 38 MUST find a certified integer
 *        witness attaining tau_perp = 38.
 *      - Tampering with a Farkas certificate MUST be detected and rejected.
 *
 * Floating-point simplex is used ONLY as an untrusted oracle to suggest a
 * candidate primal point or candidate dual support; NO floating-point result
 * is ever trusted. If the untrusted oracle ever fails to yield a verified
 * exact integer certificate, an exact __int128 rational simplex runs as
 * fallback; if even that were to fail, the program aborts with exit code 1.
 *
 * Build:
 *   gcc -O3 -Wall -Wextra -Werror certify_exact.c -o certify_exact -lm
 * Run:
 *   ./certify_exact
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXK 7
#define MAXN6 64
#define MAXN7 128
#define MAXROWS 160
#define HASH_BITS 20
#define HASH_SIZE (1 << HASH_BITS)

typedef __int128 i128;

typedef struct {
    uint8_t ord[MAXN6];
    int next;
} Node;

static Node *pool = NULL;
static int pool_cap = 200000;
static int pool_cnt = 0;
static int head_hash[HASH_SIZE];

/* Global certification counters */
static long long g_primal_certs = 0;
static long long g_farkas_certs = 0;
static long long g_exact_fallback = 0;
static long long g_k7_lp_calls = 0;
static long long g_k7_leaves = 0;
static long long g_k7_dp_pruned = 0;

/* ---------- Exact __int128 helpers ---------- */

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* ---------- Hashing for chamber permutations ---------- */

static uint64_t hash_ord(const uint8_t *ord, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= ord[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int find_ord(const uint8_t *ord, int n) {
    uint64_t h = hash_ord(ord, n) & (HASH_SIZE - 1);
    for (int p = head_hash[h]; p != -1; p = pool[p].next) {
        if (memcmp(pool[p].ord, ord, n) == 0) return p;
    }
    return -1;
}

static int insert_ord(const uint8_t *ord, int n) {
    int p = find_ord(ord, n);
    if (p != -1) return p;
    if (pool_cnt >= pool_cap) {
        fprintf(stderr, "FATAL: chamber pool overflow\n");
        exit(1);
    }
    uint64_t h = hash_ord(ord, n) & (HASH_SIZE - 1);
    int id = pool_cnt++;
    memcpy(pool[id].ord, ord, n);
    pool[id].next = head_hash[h];
    head_hash[h] = id;
    return id;
}

/* ---------- Exact verification primitives (ZERO FLOATS) ---------- */

/*
 * Verify an exact integer primal witness D[0..k-1] > 0 against all rows:
 *   W[j] = sum_{t=0}^j D[t],  and  sum_{j=0}^{k-1} rows[i][j] * W[j] > 0.
 */
static int verify_primal_exact(const int rows[][MAXK], int nrows, int k,
                               const int64_t *D, int64_t *W_out) {
    i128 W[MAXK];
    i128 acc = 0;
    for (int j = 0; j < k; j++) {
        if (D[j] <= 0) return 0;
        acc += (i128)D[j];
        W[j] = acc;
    }
    for (int i = 0; i < nrows; i++) {
        i128 dot = 0;
        for (int j = 0; j < k; j++) {
            dot += (i128)rows[i][j] * W[j];
        }
        if (dot <= 0) return 0;
    }
    if (W_out) {
        for (int j = 0; j < k; j++) {
            if (W[j] > (i128)INT64_MAX) return 0;
            W_out[j] = (int64_t)W[j];
        }
    }
    return 1;
}

/*
 * Verify directly in exact integer arithmetic that W[0..k-1] satisfies
 * 0 < W[0] < W[1] < ... < W[k-1] AND its subset sums sort strictly to ord[0..2^k-1].
 */
static int verify_witness_matches_ord(const int64_t *W, int k, const uint8_t *ord) {
    for (int j = 0; j < k; j++) {
        if (W[j] <= 0) return 0;
        if (j > 0 && W[j] <= W[j - 1]) return 0;
    }
    int N = 1 << k;
    i128 sums[MAXN7];
    sums[0] = 0;
    for (int mask = 1; mask < N; mask++) {
        int lsb = __builtin_ctz(mask);
        sums[mask] = sums[mask ^ (1 << lsb)] + (i128)W[lsb];
    }
    /* Check ord is a permutation of 0..N-1 and sums[ord[t]] is strictly increasing */
    uint8_t seen[MAXN7];
    memset(seen, 0, (size_t)N);
    for (int t = 0; t < N; t++) {
        uint8_t m = ord[t];
        if (m >= N || seen[m]) return 0;
        seen[m] = 1;
        if (t > 0 && sums[ord[t]] <= sums[ord[t - 1]]) return 0;
    }
    return 1;
}

/*
 * Build integer matrix C (m x k) in d-coordinates where m = nrows + k:
 *   For 0 <= i < nrows:  C[i][j] = sum_{t=j}^{k-1} rows[i][t]
 *   For nrows <= i < nrows + k: C[i][j] = (j == i - nrows) ? 1 : 0
 * System C d > 0 is equivalent to rows * W > 0 with 0 < W_0 < ... < W_{k-1}.
 */
static void build_C(const int rows[][MAXK], int nrows, int k, int C[][MAXK]) {
    for (int i = 0; i < nrows; i++) {
        int acc = 0;
        for (int j = k - 1; j >= 0; j--) {
            acc += rows[i][j];
            C[i][j] = acc;
        }
    }
    for (int j = 0; j < k; j++) {
        for (int t = 0; t < k; t++) C[nrows + j][t] = (t == j) ? 1 : 0;
    }
}

/*
 * Verify an exact integer Farkas infeasibility certificate:
 *   lambda[0..p-1] >= 0, at least one lambda[t] > 0, valid row indices
 *   idx[0..p-1] in [0, m-1], and sum_{t=0}^{p-1} lambda[t] * C[idx[t]][j] == 0
 *   for every j = 0..k-1.
 */
static int verify_farkas_exact(const int C[][MAXK], int m, int k,
                               const int *idx, const i128 *lam, int p) {
    if (p <= 0) return 0;
    i128 sum_lam = 0;
    for (int t = 0; t < p; t++) {
        if (idx[t] < 0 || idx[t] >= m) return 0;
        if (lam[t] < 0) return 0;
        sum_lam += lam[t];
    }
    if (sum_lam <= 0) return 0;
    for (int j = 0; j < k; j++) {
        i128 dot = 0;
        for (int t = 0; t < p; t++) {
            dot += lam[t] * (i128)C[idx[t]][j];
        }
        if (dot != 0) return 0;
    }
    return 1;
}

/* ---------- Exact integer nullspace + Caratheodory extraction ---------- */

/*
 * Given a small k x p integer matrix M (p <= MAXK + 2) whose columns are
 * C[idx[0..p-1]], compute one exact integer nullspace vector u != 0 corresponding
 * to a free column. Returns the number of free columns (nullity = p - rank).
 * If nullity >= 1, writes an exact integer null vector into u_out[0..p-1].
 */
static int exact_nullspace_vector(const int C[][MAXK], int k,
                                  const int *idx, int p, i128 *u_out) {
    i128 A[MAXK][MAXK + 4];
    for (int r = 0; r < k; r++) {
        for (int c = 0; c < p; c++) {
            A[r][c] = (i128)C[idx[c]][r];
        }
    }
    int piv_col[MAXK];
    int is_piv[MAXK + 4];
    memset(is_piv, 0, sizeof(is_piv));
    int rank = 0;

    for (int col = 0; col < p && rank < k; col++) {
        int prow = -1;
        for (int r = rank; r < k; r++) {
            if (A[r][col] != 0) { prow = r; break; }
        }
        if (prow == -1) continue;
        if (prow != rank) {
            for (int c = 0; c < p; c++) {
                i128 tmp = A[rank][c];
                A[rank][c] = A[prow][c];
                A[prow][c] = tmp;
            }
        }
        i128 pv = A[rank][col];
        for (int r = 0; r < k; r++) {
            if (r == rank || A[r][col] == 0) continue;
            i128 factor = A[r][col];
            i128 g = i128_gcd(pv, factor);
            i128 mul_r = pv / g;
            i128 mul_p = factor / g;
            for (int c = 0; c < p; c++) {
                A[r][c] = A[r][c] * mul_r - A[rank][c] * mul_p;
            }
            /* Reduce row r by its gcd to keep integers tiny */
            i128 rg = 0;
            for (int c = 0; c < p; c++) {
                if (A[r][c] != 0) rg = (rg == 0) ? i128_abs(A[r][c]) : i128_gcd(rg, A[r][c]);
            }
            if (rg > 1) {
                for (int c = 0; c < p; c++) A[r][c] /= rg;
            }
        }
        piv_col[rank] = col;
        is_piv[col] = 1;
        rank++;
    }

    int nullity = p - rank;
    if (nullity <= 0) return 0;

    /* Pick the first free column and solve for exact integer null vector */
    int free_c = -1;
    for (int c = 0; c < p; c++) {
        if (!is_piv[c]) { free_c = c; break; }
    }
    /* LCM of pivot diagonals A[r][piv_col[r]] */
    i128 denom = 1;
    for (int r = 0; r < rank; r++) {
        i128 d = i128_abs(A[r][piv_col[r]]);
        i128 g = i128_gcd(denom, d);
        denom = (denom / g) * d;
    }
    for (int c = 0; c < p; c++) u_out[c] = 0;
    u_out[free_c] = denom;
    for (int r = 0; r < rank; r++) {
        /* A[r][piv] * u[piv] + A[r][free_c] * denom == 0 */
        u_out[piv_col[r]] = -(A[r][free_c] * (denom / A[r][piv_col[r]]));
    }
    /* Normalize by gcd */
    i128 ug = 0;
    for (int c = 0; c < p; c++) {
        if (u_out[c] != 0) ug = (ug == 0) ? i128_abs(u_out[c]) : i128_gcd(ug, u_out[c]);
    }
    if (ug > 1) {
        for (int c = 0; c < p; c++) u_out[c] /= ug;
    }
    return nullity;
}

/*
 * Given candidate active row indices idx[0..p-1] and approximate positive weights
 * alpha[0..p-1] from simplex, extract and verify an EXACT integer Farkas vector.
 */
static int extract_exact_farkas(const int C[][MAXK], int m, int k,
                                int *idx, double *alpha, int p) {
    i128 u[MAXK + 4];
    while (p >= 1) {
        int nullity = exact_nullspace_vector(C, k, idx, p, u);
        if (nullity <= 0) return 0;

        /* Check if u or -u is already nonnegative! */
        int all_nonneg = 1, all_nonpos = 1;
        for (int c = 0; c < p; c++) {
            if (u[c] < 0) all_nonneg = 0;
            if (u[c] > 0) all_nonpos = 0;
        }
        if (all_nonneg || all_nonpos) {
            if (all_nonpos) {
                for (int c = 0; c < p; c++) u[c] = -u[c];
            }
            if (verify_farkas_exact(C, m, k, idx, u, p)) return 1;
            return 0;
        }
        if (nullity == 1) {
            /* 1D nullspace has mixed signs => no positive vector in span */
            return 0;
        }
        /* Caratheodory reduction: alpha <- alpha - theta * u to zero one coordinate */
        double theta = 1e300;
        int drop = -1;
        for (int c = 0; c < p; c++) {
            if (u[c] > 0) {
                double ratio = alpha[c] / (double)u[c];
                if (ratio < theta) { theta = ratio; drop = c; }
            }
        }
        if (drop == -1) return 0;
        for (int c = 0; c < p; c++) {
            alpha[c] -= theta * (double)u[c];
            if (alpha[c] < 0) alpha[c] = 0;
        }
        idx[drop] = idx[p - 1];
        alpha[drop] = alpha[p - 1];
        p--;
    }
    return 0;
}

/* ---------- Exact __int128 rational simplex fallback (ZERO FLOATS) ---------- */

typedef struct { i128 n, d; } Frac;

static Frac f_norm(i128 n, i128 d) {
    if (d < 0) { n = -n; d = -d; }
    if (n == 0) return (Frac){0, 1};
    i128 g = i128_gcd(n, d);
    return (Frac){n / g, d / g};
}
static Frac f_add(Frac a, Frac b) {
    i128 g = i128_gcd(a.d, b.d);
    return f_norm(a.n * (b.d / g) + b.n * (a.d / g), (a.d / g) * b.d);
}
static Frac f_mul(Frac a, Frac b) {
    if (a.n == 0 || b.n == 0) return (Frac){0, 1};
    i128 g1 = i128_gcd(a.n, b.d);
    i128 g2 = i128_gcd(b.n, a.d);
    return f_norm((a.n / g1) * (b.n / g2), (a.d / g2) * (b.d / g1));
}
static Frac f_div(Frac a, Frac b) {
    return f_mul(a, (Frac){b.d, b.n});
}
static Frac f_neg(Frac a) { return (Frac){-a.n, a.d}; }
static int f_cmp(Frac a, Frac b) {
    /* Compare a.n/a.d vs b.n/b.d (denominators > 0) */
    i128 g = i128_gcd(a.d, b.d);
    i128 lhs = a.n * (b.d / g);
    i128 rhs = b.n * (a.d / g);
    return (lhs > rhs) - (lhs < rhs);
}

/*
 * 100% exact __int128 rational simplex with Bland's rule.
 * Used as fallback if double oracle ever fails exact verification.
 * Returns 1 if feasible (filling verified W_out if non-NULL), 0 if infeasible
 * (after verifying an exact integer Farkas certificate). Aborts on any error.
 */
static int lp_exact_rational_fallback(const int rows[][MAXK], int nrows, int k,
                                      int64_t *W_out) {
    g_exact_fallback++;
    int C[MAXROWS + MAXK][MAXK];
    build_C(rows, nrows, k, C);
    int m = nrows + k;
    int n = k + 1;

    static Frac A[MAXROWS + MAXK + 2][MAXK + 1];
    static Frac b[MAXROWS + MAXK + 2];
    Frac obj[MAXK + 1];
    int nb[MAXK + 1], bas[MAXROWS + MAXK + 2];

    for (int i = 0; i < m; i++) {
        for (int j = 0; j < k; j++) A[i][j] = (Frac){C[i][j], 1};
        A[i][k] = (Frac){-1, 1};
        b[i] = (Frac){0, 1};
    }
    for (int j = 0; j < k; j++) A[m][j] = (Frac){-1, 1};
    A[m][k] = (Frac){0, 1};
    b[m] = (Frac){1, 1};

    for (int j = 0; j < k; j++) obj[j] = (Frac){0, 1};
    obj[k] = (Frac){1, 1};
    Frac z0 = {0, 1};

    for (int j = 0; j < n; j++) nb[j] = j;
    for (int i = 0; i <= m; i++) bas[i] = n + i;

    for (int it = 0; it < 20000; it++) {
        int enter = -1, best_v = 1000000;
        for (int j = 0; j < n; j++) {
            if (obj[j].n > 0 && nb[j] < best_v) { best_v = nb[j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1;
        Frac best_r = {0, 1};
        for (int i = 0; i <= m; i++) {
            if (A[i][enter].n < 0) {
                Frac r = f_div(f_neg(b[i]), A[i][enter]);
                int cmp = (leave == -1) ? -1 : f_cmp(r, best_r);
                if (leave == -1 || cmp < 0 || (cmp == 0 && bas[i] < bas[leave])) {
                    best_r = r;
                    leave = i;
                }
            }
        }
        if (leave == -1) {
            fprintf(stderr, "FATAL: exact simplex unexpectedly unbounded\n");
            exit(1);
        }
        Frac inv = f_div((Frac){1, 1}, A[leave][enter]);
        Frac new_b_l = f_mul(f_neg(b[leave]), inv);
        Frac new_row_l[MAXK + 1];
        for (int j = 0; j < n; j++) new_row_l[j] = f_mul(f_neg(A[leave][j]), inv);
        new_row_l[enter] = inv;

        for (int i = 0; i <= m; i++) {
            if (i == leave || A[i][enter].n == 0) continue;
            Frac f = A[i][enter];
            b[i] = f_add(b[i], f_mul(f, new_b_l));
            A[i][enter] = f_mul(f, inv);
            for (int j = 0; j < n; j++) {
                if (j != enter) A[i][j] = f_add(A[i][j], f_mul(f, new_row_l[j]));
            }
        }
        if (obj[enter].n != 0) {
            Frac of = obj[enter];
            z0 = f_add(z0, f_mul(of, new_b_l));
            obj[enter] = f_mul(of, inv);
            for (int j = 0; j < n; j++) {
                if (j != enter) obj[j] = f_add(obj[j], f_mul(of, new_row_l[j]));
            }
        }
        for (int j = 0; j < n; j++) A[leave][j] = new_row_l[j];
        b[leave] = new_b_l;
        int tmp = bas[leave]; bas[leave] = nb[enter]; nb[enter] = tmp;

        if (z0.n > 0) break;
    }

    if (z0.n > 0) {
        /* Exact rational primal witness -> clear denominators to exact integers */
        Frac df[MAXK];
        for (int j = 0; j < k; j++) df[j] = (Frac){0, 1};
        for (int i = 0; i <= m; i++) {
            if (bas[i] < k) df[bas[i]] = b[i];
        }
        i128 lcm = 1;
        for (int j = 0; j < k; j++) {
            i128 g = i128_gcd(lcm, df[j].d);
            lcm = (lcm / g) * df[j].d;
        }
        int64_t D[MAXK];
        for (int j = 0; j < k; j++) {
            i128 val = df[j].n * (lcm / df[j].d);
            if (val <= 0 || val > (i128)INT64_MAX) {
                fprintf(stderr, "FATAL: exact simplex primal overflow or nonpositive!\n");
                exit(1);
            }
            D[j] = (int64_t)val;
        }
        if (!verify_primal_exact(rows, nrows, k, D, W_out)) {
            fprintf(stderr, "FATAL: exact simplex primal verification failed!\n");
            exit(1);
        }
        g_primal_certs++;
        return 1;
    } else {
        /* Exact rational Farkas multipliers directly from obj[0..n-1] <= 0 */
        int idx[MAXK + 2];
        Frac wf[MAXK + 2];
        int p = 0;
        for (int j = 0; j < n; j++) {
            if (obj[j].n < 0) {
                int v = nb[j];
                int row_id = -1;
                if (v >= n && v < n + m) row_id = v - n;
                else if (v < k) row_id = nrows + v;
                else continue; /* s itself doesn't contribute to C */
                /* Merge if duplicate row_id (e.g. d_r and u_{nrows+r}) */
                int found = -1;
                for (int t = 0; t < p; t++) if (idx[t] == row_id) { found = t; break; }
                if (found == -1) {
                    idx[p] = row_id;
                    wf[p] = f_neg(obj[j]);
                    p++;
                } else {
                    wf[found] = f_add(wf[found], f_neg(obj[j]));
                }
            }
        }
        i128 lcm = 1;
        for (int t = 0; t < p; t++) {
            i128 g = i128_gcd(lcm, wf[t].d);
            lcm = (lcm / g) * wf[t].d;
        }
        i128 lam[MAXK + 2];
        for (int t = 0; t < p; t++) lam[t] = wf[t].n * (lcm / wf[t].d);
        if (!verify_farkas_exact(C, m, k, idx, lam, p)) {
            fprintf(stderr, "FATAL: exact simplex Farkas verification failed!\n");
            exit(1);
        }
        g_farkas_certs++;
        return 0;
    }
}

/* ---------- Certified Exact LP Solver (Untrusted Double Oracle + Exact Check) ---------- */

/*
 * Decides whether there exists W with 0 < W_0 < ... < W_{k-1} and rows * W > 0.
 * EVERY return value of 1 is backed by a verified exact integer witness W_out.
 * EVERY return value of 0 is backed by a verified exact integer Farkas certificate.
 */
static int lp_certified_exact(const int rows[][MAXK], int nrows, int k,
                              int64_t *W_out) {
    int C[MAXROWS + MAXK][MAXK];
    build_C(rows, nrows, k, C);
    int m = nrows + k;
    int n = k + 1;

    static double A[MAXROWS + MAXK + 2][MAXK + 1];
    static double b[MAXROWS + MAXK + 2];
    double obj[MAXK + 1];
    int nb[MAXK + 1], bas[MAXROWS + MAXK + 2];

    for (int i = 0; i < m; i++) {
        for (int j = 0; j < k; j++) A[i][j] = (double)C[i][j];
        A[i][k] = -1.0;
        b[i] = 0.0;
    }
    for (int j = 0; j < k; j++) A[m][j] = -1.0;
    A[m][k] = 0.0;
    b[m] = 1.0;

    for (int j = 0; j < k; j++) obj[j] = 0.0;
    obj[k] = 1.0;
    double z0 = 0.0;
    for (int j = 0; j < n; j++) nb[j] = j;
    for (int i = 0; i <= m; i++) bas[i] = n + i;

    const double EPS = 1e-12;
    int optimal = 0;
    for (int it = 0; it < 4000; it++) {
        int enter = -1, best_v = 1000000;
        for (int j = 0; j < n; j++) {
            if (obj[j] > EPS && nb[j] < best_v) { best_v = nb[j]; enter = j; }
        }
        if (enter == -1) { optimal = 1; break; }
        int leave = -1;
        double best_r = 1e300;
        for (int i = 0; i <= m; i++) {
            double aie = A[i][enter];
            if (aie < -EPS) {
                double r = -b[i] / aie;
                if (r < 0) r = 0;
                if (leave == -1 || r < best_r - 1e-13 ||
                    (fabs(r - best_r) <= 1e-13 && bas[i] < bas[leave])) {
                    best_r = r;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        double inv = 1.0 / A[leave][enter];
        double new_b_l = -b[leave] * inv;
        double new_row_l[MAXK + 1];
        for (int j = 0; j < n; j++) new_row_l[j] = -A[leave][j] * inv;
        new_row_l[enter] = inv;

        for (int i = 0; i <= m; i++) {
            if (i == leave) continue;
            double f = A[i][enter];
            if (fabs(f) > 1e-15) {
                b[i] += f * new_b_l;
                A[i][enter] = f * inv;
                for (int j = 0; j < n; j++) {
                    if (j != enter) A[i][j] += f * new_row_l[j];
                }
            }
        }
        double of = obj[enter];
        if (fabs(of) > 1e-15) {
            z0 += of * new_b_l;
            obj[enter] = of * inv;
            for (int j = 0; j < n; j++) {
                if (j != enter) obj[j] += of * new_row_l[j];
            }
        }
        for (int j = 0; j < n; j++) A[leave][j] = new_row_l[j];
        b[leave] = new_b_l;
        int tmp = bas[leave]; bas[leave] = nb[enter]; nb[enter] = tmp;

        if (z0 > 1e-7) break;
    }

    if (z0 > 1e-10) {
        /* Try exact integer primal verification at increasing scales */
        double d_approx[MAXK] = {0};
        for (int i = 0; i <= m; i++) {
            if (bas[i] < k) d_approx[bas[i]] = b[i];
        }
        static const double scales[3] = {1e5, 1e7, 1e9};
        for (int sc = 0; sc < 3; sc++) {
            int64_t D[MAXK];
            for (int j = 0; j < k; j++) {
                long long val = llround(d_approx[j] * scales[sc]);
                D[j] = (val > 0) ? (int64_t)val : 1;
            }
            if (verify_primal_exact(rows, nrows, k, D, W_out)) {
                g_primal_certs++;
                return 1;
            }
        }
        /* Rounding failed -> run 100% exact rational simplex */
        return lp_exact_rational_fallback(rows, nrows, k, W_out);
    }

    if (optimal) {
        /* Extract active dual support from obj[j] < -1e-12 and certify exact Farkas */
        int idx[MAXK + 2];
        double alpha[MAXK + 2];
        int p = 0;
        for (int j = 0; j < n; j++) {
            if (obj[j] < -1e-12) {
                int v = nb[j];
                int row_id = -1;
                if (v >= n && v < n + m) row_id = v - n;
                else if (v < k) row_id = nrows + v;
                else continue;
                int found = -1;
                for (int t = 0; t < p; t++) if (idx[t] == row_id) { found = t; break; }
                if (found == -1) {
                    idx[p] = row_id;
                    alpha[p] = -obj[j];
                    p++;
                } else {
                    alpha[found] += -obj[j];
                }
            }
        }
        if (p >= 2 && extract_exact_farkas(C, m, k, idx, alpha, p)) {
            g_farkas_certs++;
            return 0;
        }
    }

    /* Any borderline/degenerate/uncertified case -> 100% exact rational simplex */
    return lp_exact_rational_fallback(rows, nrows, k, W_out);
}

/* ---------- Helper: build unique adjacent-pair difference rows of ord ---------- */

static int build_ord_rows(const uint8_t *ord, int k, int rows[][MAXK]) {
    int N = 1 << k;
    uint16_t seen[MAXN7];
    int nrows = 0;
    for (int i = 0; i < N - 1; i++) {
        uint8_t a = ord[i], b = ord[i + 1], c = a & b;
        uint8_t a0 = a ^ c, b0 = b ^ c;
        uint16_t key = ((uint16_t)a0 << 8) | b0;
        int dup = 0;
        for (int t = 0; t < nrows; t++) if (seen[t] == key) { dup = 1; break; }
        if (!dup) {
            seen[nrows] = key;
            for (int j = 0; j < k; j++) {
                rows[nrows][j] = ((b0 >> j) & 1) - ((a0 >> j) & 1);
            }
            nrows++;
        }
    }
    return nrows;
}

static int compute_tau_ord(const uint8_t *ord, int N) {
    int tau = 0;
    for (int i = 0; i < N - 1; i++) {
        if ((ord[i] & ord[i + 1]) == 0) tau++;
    }
    return tau;
}

/* ---------- Exact Chamber Enumeration for k = 1..6 ---------- */

static void enumerate_exact_k(int k, int *out_chambers, int *out_g,
                              int *out_opt_cnt, int64_t *best_W_out) {
    int N = 1 << k;
    pool_cnt = 0;
    memset(head_hash, -1, sizeof(head_hash));

    /* Starting chamber: binary weights W = [1, 2, 4, ..., 2^{k-1}] -> ord = [0..N-1] */
    uint8_t start[MAXN6];
    int64_t start_W[MAXK];
    for (int i = 0; i < N; i++) start[i] = (uint8_t)i;
    for (int j = 0; j < k; j++) start_W[j] = (int64_t)1 << j;
    if (!verify_witness_matches_ord(start_W, k, start)) {
        fprintf(stderr, "FATAL: starting binary witness failed!\n");
        exit(1);
    }
    insert_ord(start, N);

    int best_tau = 0;
    int best_count = 0;
    int64_t best_W[MAXK] = {0};

    /* Track best witness for initial chamber */
    best_tau = compute_tau_ord(start, N);
    best_count = 1;
    memcpy(best_W, start_W, sizeof(start_W));

    int qhead = 0;
    while (qhead < pool_cnt) {
        int id = qhead++;
        uint8_t *ord = pool[id].ord;

        /* Group adjacent pairs by reduced difference (a0, b0) */
        uint16_t keys[MAXN6];
        int kf[MAXN6], kn[MAXN6];
        int nkeys = 0;
        for (int i = 0; i < N - 1; i++) {
            uint8_t a = ord[i], b = ord[i + 1], c = a & b;
            uint16_t key = ((uint16_t)(a ^ c) << 8) | (b ^ c);
            int f = -1;
            for (int t = 0; t < nkeys; t++) if (keys[t] == key) { f = t; break; }
            if (f == -1) { f = nkeys++; keys[f] = key; kf[f] = -1; }
            kn[i] = kf[f];
            kf[f] = i;
        }

        int rows[MAXROWS][MAXK];
        for (int t = 0; t < nkeys; t++) {
            uint8_t a0 = keys[t] >> 8, b0 = keys[t] & 0xFF;
            for (int j = 0; j < k; j++) {
                rows[t][j] = ((b0 >> j) & 1) - ((a0 >> j) & 1);
            }
        }

        for (int t = 0; t < nkeys; t++) {
            uint8_t a0 = keys[t] >> 8, b0 = keys[t] & 0xFF;
            /* Trivially non-flippable inside W_k = {0 < w_1 < ... < w_k}:
             *   a0 == 0  => w(b0) > 0 always
             *   |a0|==|b0|==1 => w_j > w_i always */
            if (a0 == 0) continue;
            if ((a0 & (a0 - 1)) == 0 && (b0 & (b0 - 1)) == 0) continue;

            uint8_t cand[MAXN6];
            memcpy(cand, ord, (size_t)N);
            for (int idx = kf[t]; idx != -1; idx = kn[idx]) {
                uint8_t tmp = cand[idx];
                cand[idx] = cand[idx + 1];
                cand[idx + 1] = tmp;
            }
            if (find_ord(cand, N) != -1) continue;

            /* Flip row t and run 100% exact certified LP */
            for (int j = 0; j < k; j++) rows[t][j] = -rows[t][j];
            int feas = lp_certified_exact(rows, nkeys, k, NULL);
            for (int j = 0; j < k; j++) rows[t][j] = -rows[t][j];

            if (feas) {
                /* Certify cand directly with its OWN exact integer witness W_cand! */
                int cand_rows[MAXROWS][MAXK];
                int cand_nrows = build_ord_rows(cand, k, cand_rows);
                int64_t W_cand[MAXK];
                if (!lp_certified_exact(cand_rows, cand_nrows, k, W_cand) ||
                    !verify_witness_matches_ord(W_cand, k, cand)) {
                    fprintf(stderr, "FATAL: feasible neighbor failed direct witness check!\n");
                    exit(1);
                }
                insert_ord(cand, N);
                int tau = compute_tau_ord(cand, N);
                if (tau > best_tau) {
                    best_tau = tau;
                    best_count = 1;
                    memcpy(best_W, W_cand, sizeof(best_W));
                } else if (tau == best_tau) {
                    best_count++;
                }
            }
        }
    }

    *out_chambers = pool_cnt;
    *out_g = best_tau;
    *out_opt_cnt = best_count;
    if (best_W_out) memcpy(best_W_out, best_W, sizeof(best_W));
}

/* ---------- Exact Branch-and-Bound Certification for k = 7 ---------- */

static int G_TARGET = 39;
static const uint8_t *G_ord = NULL;
static int G_min_i[65];
static int G_suf[65][65][2];
static uint8_t G_path[64];
static int G_found = 0;
static int64_t G_found_W[7];

static int check_partial_lp_k7(int len) {
    static int rows[MAXROWS][MAXK];
    uint16_t seen_keys[MAXROWS];
    int nrows = 0;

    /* 1. All adjacent-pair constraints of parent pi_6 (necessary since C_7 projects to C_6) */
    for (int i = 0; i < 63; i++) {
        uint8_t a = G_ord[i], b = G_ord[i + 1], c = a & b;
        uint8_t a0 = a ^ c, b0 = b ^ c;
        uint16_t key = ((uint16_t)a0 << 8) | b0;
        int dup = 0;
        for (int t = 0; t < nrows; t++) if (seen_keys[t] == key) { dup = 1; break; }
        if (!dup) {
            seen_keys[nrows] = key;
            for (int j = 0; j < 6; j++) rows[nrows][j] = ((b0 >> j) & 1) - ((a0 >> j) & 1);
            rows[nrows][6] = 0;
            nrows++;
        }
    }
    /* 2. Cross-list adjacent-pair constraints of prefix G_path[0..len-1] */
    for (int i = 0; i < len - 1; i++) {
        uint8_t a = G_path[i], b = G_path[i + 1];
        if (((a ^ b) & 64) == 0) continue; /* Same list => already implied by pi_6 */
        uint8_t c = a & b;
        uint8_t a0 = a ^ c, b0 = b ^ c;
        uint16_t key = ((uint16_t)a0 << 8) | b0;
        int dup = 0;
        for (int t = 0; t < nrows; t++) if (seen_keys[t] == key) { dup = 1; break; }
        if (!dup) {
            seen_keys[nrows] = key;
            for (int j = 0; j < 7; j++) rows[nrows][j] = ((b0 >> j) & 1) - ((a0 >> j) & 1);
            nrows++;
        }
    }
    /* 3. At leaf len == 64, midpoint constraint B_63 < [7] \ B_63 */
    if (len == 64) {
        uint8_t a0 = G_path[63], b0 = G_path[63] ^ 127;
        uint16_t key = ((uint16_t)a0 << 8) | b0;
        int dup = 0;
        for (int t = 0; t < nrows; t++) if (seen_keys[t] == key) { dup = 1; break; }
        if (!dup) {
            seen_keys[nrows] = key;
            for (int j = 0; j < 7; j++) rows[nrows][j] = ((b0 >> j) & 1) - ((a0 >> j) & 1);
            nrows++;
        }
    }

    g_k7_lp_calls++;
    return lp_certified_exact(rows, nrows, 7, (len == 64) ? G_found_W : NULL);
}

static void dfs_k7(int i, int j, int last, int score) {
    if (G_found) return;
    int s = i + j;
    if (score + G_suf[i][j][last] < G_TARGET) return;

    if (s == 28 || s == 44 || s == 54) {
        if (!check_partial_lp_k7(s)) return; /* Certified by exact integer Farkas! */
    }
    if (s == 64) {
        g_k7_leaves++;
        if (check_partial_lp_k7(64)) {
            /* Double-check the full 128-element ordering and exact tau_perp */
            uint8_t full[128];
            for (int t = 0; t < 64; t++) {
                full[t] = G_path[t];
                full[127 - t] = G_path[t] ^ 127;
            }
            if (!verify_witness_matches_ord(G_found_W, 7, full)) {
                fprintf(stderr, "FATAL: k=7 leaf witness mismatch!\n");
                exit(1);
            }
            int exact_tau = compute_tau_ord(full, 128);
            if (exact_tau != score + 1) {
                fprintf(stderr, "FATAL: k=7 palindromic score mismatch (%d vs %d)!\n",
                        exact_tau, score + 1);
                exit(1);
            }
            G_found = exact_tau;
        }
        return;
    }

    uint8_t prev = G_path[s - 1];
    /* Branch 1: emit L0[i] */
    if (i < 64) {
        uint8_t cur = G_ord[i];
        int add = ((prev & cur) == 0) + ((prev | cur) == 127);
        if (score + add + G_suf[i + 1][j][0] >= G_TARGET) {
            G_path[s] = cur;
            dfs_k7(i + 1, j, 0, score + add);
        }
    }
    /* Branch 2: emit L1[j] (legal only if i >= G_min_i[j + 1]) */
    if (j < 64 && i >= G_min_i[j + 1]) {
        uint8_t cur = G_ord[j] | 64;
        int add = ((prev & cur) == 0) + ((prev | cur) == 127);
        if (score + add + G_suf[i][j + 1][1] >= G_TARGET) {
            G_path[s] = cur;
            dfs_k7(i, j + 1, 1, score + add);
        }
    }
}

static void check_parent_chamber_k7(const uint8_t *ord) {
    G_ord = ord;
    int pos[64];
    for (int i = 0; i < 64; i++) pos[ord[i]] = i;

    G_min_i[0] = 0;
    for (int j = 0; j < 64; j++) {
        uint8_t m = ord[j];
        int req = j + 1; /* w(m) + w_7 > w(m) */
        if ((m & 32) == 0 && pos[m | 32] + 1 > req) {
            req = pos[m | 32] + 1; /* w(m) + w_7 > w(m) + w_6 */
        }
        if (j > 0 && G_min_i[j] > req) req = G_min_i[j];
        G_min_i[j + 1] = req;
    }

    /* Backward DP over (i, j, last) with i + j <= 64 */
    for (int i = 0; i <= 64; i++) {
        int j = 64 - i;
        /* At s = 64: if last == 0, B_64 = [7] \ B_63 = L1[j], so j < 64 and i >= G_min_i[j+1].
         * If last == 1, B_64 = [7] \ B_63 = L0[i], so i < 64.
         * In either case (B_63, B_64) is always coprime (+1). */
        G_suf[i][j][0] = (j < 64 && i >= G_min_i[j + 1]) ? 1 : -1000000;
        G_suf[i][j][1] = (i < 64) ? 1 : -1000000;
    }
    for (int s = 63; s >= 1; s--) {
        for (int i = 0; i <= s; i++) {
            int j = s - i;
            for (int last = 0; last < 2; last++) {
                if ((last == 0 && i == 0) || (last == 1 && j == 0)) {
                    G_suf[i][j][last] = -1000000;
                    continue;
                }
                uint8_t prev = (last == 0) ? ord[i - 1] : (ord[j - 1] | 64);
                int best = -1000000;
                if (i < 64 && G_suf[i + 1][j][0] > -500000) {
                    uint8_t cur = ord[i];
                    int add = ((prev & cur) == 0) + ((prev | cur) == 127);
                    if (add + G_suf[i + 1][j][0] > best) best = add + G_suf[i + 1][j][0];
                }
                if (j < 64 && i >= G_min_i[j + 1] && G_suf[i][j + 1][1] > -500000) {
                    uint8_t cur = ord[j] | 64;
                    int add = ((prev & cur) == 0) + ((prev | cur) == 127);
                    if (add + G_suf[i][j + 1][1] > best) best = add + G_suf[i][j + 1][1];
                }
                G_suf[i][j][last] = best;
            }
        }
    }

    if (G_suf[1][0][0] < G_TARGET) {
        g_k7_dp_pruned++;
        return;
    }
    G_path[0] = ord[0];
    dfs_k7(1, 0, 0, 0);
}

/* ---------- Verify explicit witness directly ---------- */

static int eval_exact_witness_k(const int64_t *W, int k) {
    for (int j = 0; j < k; j++) {
        if (W[j] <= 0 || (j > 0 && W[j] <= W[j - 1])) return -1;
    }
    int N = 1 << k;
    i128 sums[MAXN7];
    uint8_t ord[MAXN7];
    for (int m = 0; m < N; m++) {
        i128 s = 0;
        for (int j = 0; j < k; j++) if ((m >> j) & 1) s += (i128)W[j];
        sums[m] = s;
        ord[m] = (uint8_t)m;
    }
    /* Insertion sort (N <= 128) */
    for (int i = 1; i < N; i++) {
        uint8_t key = ord[i];
        int j = i - 1;
        while (j >= 0 && sums[ord[j]] > sums[key]) {
            ord[j + 1] = ord[j];
            j--;
        }
        ord[j + 1] = key;
    }
    for (int i = 0; i < N - 1; i++) {
        if (sums[ord[i]] == sums[ord[i + 1]]) return -1; /* tie! */
    }
    return compute_tau_ord(ord, N);
}

/* ---------- Built-in Negative Controls ---------- */

static void run_negative_controls(void) {
    printf("\n=== RUNNING BUILT-IN NEGATIVE & POSITIVE CONTROLS ===\n");

    /* Control 1: Tampered Farkas certificate MUST be rejected */
    int C_test[3][MAXK] = {{0}};
    C_test[0][0] = 1;  C_test[0][1] = 0;
    C_test[1][0] = -1; C_test[1][1] = 0;
    C_test[2][0] = 0;  C_test[2][1] = 1;
    int idx_ok[2] = {0, 1};
    i128 lam_ok[2] = {1, 1};
    i128 lam_bad_val[2] = {1, 2};
    i128 lam_bad_neg[2] = {1, -1};
    if (!verify_farkas_exact(C_test, 3, 2, idx_ok, lam_ok, 2)) {
        fprintf(stderr, "CONTROL FAILED: valid Farkas certificate rejected!\n");
        exit(1);
    }
    if (verify_farkas_exact(C_test, 3, 2, idx_ok, lam_bad_val, 2) ||
        verify_farkas_exact(C_test, 3, 2, idx_ok, lam_bad_neg, 2)) {
        fprintf(stderr, "CONTROL FAILED: tampered Farkas certificate accepted!\n");
        exit(1);
    }
    printf("  [PASS] Control 1: Valid Farkas accepted; tampered/negative Farkas rejected.\n");

    /* Control 2: Lowering k=7 target from 39 to 38 MUST find a certified witness */
    G_TARGET = 38;
    G_found = 0;
    int found_at = -1;
    for (int id = 0; id < pool_cnt; id++) {
        check_parent_chamber_k7(pool[id].ord);
        if (G_found) {
            found_at = id;
            break;
        }
    }
    if (G_found != 38) {
        fprintf(stderr, "CONTROL FAILED: k=7 with TARGET=38 did not find tau_perp=38!\n");
        exit(1);
    }
    printf("  [PASS] Control 2: Lowering k=7 target to 38 found certified witness at parent chamber %d: W = [",
           found_at);
    for (int j = 0; j < 7; j++) printf("%lld%s", (long long)G_found_W[j], j < 6 ? ", " : "");
    printf("] (exact tau_perp = %d).\n", G_found);
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pool = malloc((size_t)pool_cap * sizeof(Node));
    if (!pool) { fprintf(stderr, "OOM\n"); return 1; }

    static const int expected_chambers[7] = {0, 1, 1, 2, 14, 516, 124187};
    static const int expected_g[7]        = {0, 1, 2, 4,  7,  13,     22};

    printf("=== ZERO-FLOAT EXACT CERTIFICATION FOR ERDOS #1100 (k = 1..6) ===\n");
    for (int k = 1; k <= 6; k++) {
        int ch = 0, gk = 0, opt_cnt = 0;
        int64_t best_W[MAXK] = {0};
        enumerate_exact_k(k, &ch, &gk, &opt_cnt, best_W);
        int recheck = eval_exact_witness_k(best_W, k);
        if (ch != expected_chambers[k] || gk != expected_g[k] || recheck != gk) {
            fprintf(stderr, "FATAL mismatch at k=%d: ch=%d, g=%d, recheck=%d\n",
                    k, ch, gk, recheck);
            return 1;
        }
        printf("  k=%d: chambers=%7d (OEIS A009997 exact) | g(%d)=%2d (opt chambers=%3d) | W=[",
               k, ch, k, gk, opt_cnt);
        for (int j = 0; j < k; j++) printf("%lld%s", (long long)best_W[j], j + 1 < k ? ", " : "");
        printf("]\n");
        fflush(stdout);
    }
    printf("  Cumulative k=1..6 certificates: primal=%lld, exact_farkas=%lld, exact_simplex_fallback=%lld\n\n",
           g_primal_certs, g_farkas_certs, g_exact_fallback);

    /* Phase 2: Exact certification of g(7) = 38 */
    printf("=== ZERO-FLOAT EXACT CERTIFICATION FOR k = 7 ===\n");
    int64_t witness_k7[7] = {28, 44, 56, 90, 110, 124, 133};
    int tau7 = eval_exact_witness_k(witness_k7, 7);
    if (tau7 != 38) {
        fprintf(stderr, "FATAL: k=7 witness gave %d != 38\n", tau7);
        return 1;
    }
    printf("  Lower bound verified (exact integer arithmetic): W = [28, 44, 56, 90, 110, 124, 133] -> tau_perp = %d\n",
           tau7);

    long long farkas_before = g_farkas_certs;
    long long primal_before = g_primal_certs;
    long long fallback_before = g_exact_fallback;

    G_TARGET = 39;
    G_found = 0;
    for (int id = 0; id < pool_cnt; id++) {
        check_parent_chamber_k7(pool[id].ord);
        if (G_found) {
            fprintf(stderr, "UNEXPECTED: found k=7 with tau_perp=%d >= 39!\n", G_found);
            return 1;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    printf("  Upper bound g(7) <= 38 CERTIFIED across all %d parent k=6 chambers:\n", pool_cnt);
    printf("    Parent chambers pruned purely by exact palindromic DP: %lld / %d\n",
           g_k7_dp_pruned, pool_cnt);
    printf("    Parent chambers entering exact LP branch-and-bound:    %lld / %d\n",
           (long long)pool_cnt - g_k7_dp_pruned, pool_cnt);
    printf("    k=7 LP calls: %lld | leaves reached: %lld\n", g_k7_lp_calls, g_k7_leaves);
    printf("    k=7 exact Farkas certificates verified:  %lld\n", g_farkas_certs - farkas_before);
    printf("    k=7 exact primal certificates verified:  %lld\n", g_primal_certs - primal_before);
    printf("    k=7 exact rational simplex fallbacks:    %lld\n", g_exact_fallback - fallback_before);
    printf("  CERTIFIED EXACT RESULT: g(1..7) = [1, 2, 4, 7, 13, 22, 38] (elapsed %.2fs)\n",
           elapsed);

    run_negative_controls();

    printf("\nALL ZERO-FLOAT EXACT CERTIFICATIONS AND CONTROLS PASSED!\n");
    free(pool);
    return 0;
}
