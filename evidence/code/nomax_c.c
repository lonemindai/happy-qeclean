/* nomax_c.c - bar 4 instrument (ticket 20261127-einstein-wall3-nomax).
 * Builds the corner-level {6,4} mosaic exactly as tools/wall3_rt.py:vertex_tiling (same vertex
 * ids, same tile order), then for a set of sources u checks, in the skeleton Gamma_r of B_r:
 *   - NoInteriorMax: interior corners v != u with no strictly farther neighbour (the S0 count);
 *   - PROOF A5/A6 on the patch: #predecessors <= 2, a pair of predecessors is never opposite,
 *     #successors >= 2;
 *   - PROOF B2 (optional, --convex): d_r(u,.) == d_{r+1}(u,.) on the vertices of B_r;
 *   - PROOF B1 on B_r itself: sum_bdry (3 - 2 i) - 2 V_int == 6, and the structural facts
 *     (interior corners in 4 tiles, boundary corners in 1 or 2, Euler characteristic 1).
 * usage: nomax_c <r> <threads> all|sample:N:SEED|allv [--convex] [--dump tiles.txt]
 * Exact integer arithmetic only.  Output: one JSON line on stdout.
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int32_t i32;
static i32 *tiles;      /* 6 per tile */
static long nT_all, nv_all;
static long *nT_at, *nv_at; /* per layer */
static i32 *bverts_r; static long nb_r;
static i32 *bverts_r1; static long nb_r1;

static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) { fprintf(stderr, "oom %zu\n", n); exit(3); } return p; }

/* vertex_tiling(rmax), keeping the boundary of layers rr and rr+1 */
static void build(int rmax, int rr) {
    long capT = 16, capV = 64;
    tiles = xmalloc(sizeof(i32) * 6 * capT);
    nT_at = xmalloc(sizeof(long) * (rmax + 2)); nv_at = xmalloc(sizeof(long) * (rmax + 2));
    long nv = 6, nT = 1;
    for (int i = 0; i < 6; i++) tiles[i] = i;
    long m = 6;
    i32 *bv = xmalloc(sizeof(i32) * m);
    unsigned char *k = xmalloc(capV);
    for (int i = 0; i < 6; i++) { bv[i] = i; k[i] = 1; }
    nT_at[0] = 1; nv_at[0] = 6;
    if (rr == 0) { bverts_r = xmalloc(sizeof(i32) * m); memcpy(bverts_r, bv, sizeof(i32) * m); nb_r = m; }
    for (int layer = 0; layer < rmax; layer++) {
        /* radial vertices */
        long *radst = xmalloc(sizeof(long) * m); int *radc = xmalloc(sizeof(int) * m);
        for (long i = 0; i < m; i++) { int c = 4 - k[bv[i]] - 1; radst[i] = nv; radc[i] = c; nv += c; }
        long newm = 0;
        for (long i = 0; i < m; i++) newm += (k[bv[i]] == 1) ? 7 : 3;
        long addT = 0;
        for (long i = 0; i < m; i++) addT += (k[bv[i]] == 1) ? 2 : 1;
        if (nT + addT > capT) { while (nT + addT > capT) capT *= 2; tiles = realloc(tiles, sizeof(i32) * 6 * capT); if (!tiles) exit(3); }
        long vmax = nv + 5 * m + 8;
        if (vmax > capV) { while (vmax > capV) capV *= 2; k = realloc(k, capV); if (!k) exit(3); }
        i32 *nb = xmalloc(sizeof(i32) * newm); long p = 0;
        unsigned char *nk = xmalloc(newm);
        for (long i = 0; i < m; i++) {
            i32 u = bv[i], u1 = bv[(i + 1) % m];
            int nvt = 4 - k[u] - 2;
            for (int j = 1; j <= nvt; j++) {
                i32 rj = radst[i] + j - 1, rj1 = radst[i] + j;
                i32 F0 = nv, F1 = nv + 1, F2 = nv + 2; nv += 3;
                i32 *t = tiles + 6 * nT++;
                t[0] = rj1; t[1] = u; t[2] = rj; t[3] = F0; t[4] = F1; t[5] = F2;
                nb[p] = rj; nk[p++] = 2; nb[p] = F0; nk[p++] = 1; nb[p] = F1; nk[p++] = 1; nb[p] = F2; nk[p++] = 1;
            }
            i32 rl = radst[i] + radc[i] - 1, rn = radst[(i + 1) % m];
            i32 X0 = nv, X1 = nv + 1; nv += 2;
            i32 *t = tiles + 6 * nT++;
            t[0] = u1; t[1] = u; t[2] = rl; t[3] = X0; t[4] = X1; t[5] = rn;
            nb[p] = rl; nk[p++] = 2; nb[p] = X0; nk[p++] = 1; nb[p] = X1; nk[p++] = 1;
        }
        if (p != newm) { fprintf(stderr, "count mismatch\n"); exit(4); }
        if (nv > capV) { while (nv > capV) capV *= 2; k = realloc(k, capV); }
        for (long i = 0; i < newm; i++) k[nb[i]] = nk[i];
        free(bv); free(nk); free(radst); free(radc);
        bv = nb; m = newm;
        nT_at[layer + 1] = nT; nv_at[layer + 1] = nv;
        if (layer + 1 == rr) { bverts_r = xmalloc(sizeof(i32) * m); memcpy(bverts_r, bv, sizeof(i32) * m); nb_r = m; }
        if (layer + 1 == rr + 1) { bverts_r1 = xmalloc(sizeof(i32) * m); memcpy(bverts_r1, bv, sizeof(i32) * m); nb_r1 = m; }
    }
    nT_all = nT; nv_all = nv;
    free(bv); free(k);
}

/* adjacency of the skeleton of the first nT tiles over nv vertices: 4 slots per vertex */
static i32 *make_adj(long nT, long nv, int *ok) {
    i32 *a = xmalloc(sizeof(i32) * 4 * nv);
    for (long i = 0; i < 4 * nv; i++) a[i] = -1;
    *ok = 1;
    for (long t = 0; t < nT; t++) for (int l = 0; l < 6; l++) {
        i32 x = tiles[6 * t + l], y = tiles[6 * t + (l + 1) % 6];
        for (int s = 0; s < 2; s++) {
            i32 p = s ? y : x, q = s ? x : y;
            int j; for (j = 0; j < 4; j++) { if (a[4 * p + j] == q) break; if (a[4 * p + j] < 0) { a[4 * p + j] = q; break; } }
            if (j == 4) *ok = 0;
        }
    }
    return a;
}

static i32 *adjr, *adjr1; static long nvr, nvr1;
static unsigned char *isb;       /* boundary corner of B_r */
static i32 *pairs;               /* 4 corner pairs (8 ints) per interior vertex of B_r */
static i32 *srcs; static long nsrc; static int nthreads; static int do_convex;

typedef struct { long sources, interior_checks, maxima, pred_gt2, opp_pred, succ_lt2, conv_bad_sources, conv_bad_pairs; long hist_pred[5]; int tid; } acc_t;

static void bfs(const i32 *adj, long nv, i32 src, i32 *d, i32 *q) {
    for (long i = 0; i < nv; i++) d[i] = -1;
    long h = 0, tl = 0; d[src] = 0; q[tl++] = src;
    while (h < tl) { i32 x = q[h++]; for (int j = 0; j < 4; j++) { i32 y = adj[4 * x + j]; if (y >= 0 && d[y] < 0) { d[y] = d[x] + 1; q[tl++] = y; } } }
}

static void *worker(void *arg) {
    acc_t *A = arg;
    i32 *d = xmalloc(sizeof(i32) * nvr), *q = xmalloc(sizeof(i32) * (do_convex ? nvr1 : nvr));
    i32 *d1 = do_convex ? xmalloc(sizeof(i32) * nvr1) : NULL;
    for (long si = A->tid; si < nsrc; si += nthreads) {
        i32 u = srcs[si];
        bfs(adjr, nvr, u, d, q);
        A->sources++;
        for (long v = 0; v < nvr; v++) {
            if (isb[v] || v == u) continue;
            int np = 0, ns = 0; i32 P[4];
            for (int j = 0; j < 4; j++) { i32 w = adjr[4 * v + j]; if (w < 0) continue; if (d[w] < d[v]) P[np++] = w; else if (d[w] > d[v]) ns++; }
            A->interior_checks++;
            A->hist_pred[np]++;
            if (ns == 0) A->maxima++;
            if (np > 2) A->pred_gt2++;
            if (ns < 2) A->succ_lt2++;
            if (np == 2) {
                int found = 0;
                for (int c = 0; c < 4; c++) {
                    i32 a = pairs[8 * v + 2 * c], b = pairs[8 * v + 2 * c + 1];
                    if ((a == P[0] && b == P[1]) || (a == P[1] && b == P[0])) found = 1;
                }
                if (!found) A->opp_pred++;
            }
        }
        if (do_convex) {
            bfs(adjr1, nvr1, u, d1, q);
            long bad = 0;
            for (long x = 0; x < nvr; x++) if (d[x] != d1[x]) bad++;
            if (bad) { A->conv_bad_sources++; A->conv_bad_pairs += bad; }
        }
    }
    free(d); free(q); free(d1);
    return NULL;
}

static uint64_t rng_s;
static uint64_t xs(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: nomax_c r threads all|sample:N:SEED|allv [--convex] [--dump f]\n"); return 2; }
    int r = atoi(argv[1]); nthreads = atoi(argv[2]); const char *spec = argv[3];
    const char *dump = NULL;
    if (!strcmp(spec, "control4")) {
        /* positive control (S0's): 4-cycle 0-1-2-3-0, boundary {0,1,3}, interior {2}, source 0:
           d = (0,1,2,1), so vertex 2 is an interior local maximum and must be counted. */
        nvr = 4; nthreads = 1;
        adjr = xmalloc(sizeof(i32) * 16); for (int i = 0; i < 16; i++) adjr[i] = -1;
        int e[4][2] = {{0, 1}, {1, 2}, {2, 3}, {3, 0}};
        for (int i = 0; i < 4; i++) for (int s = 0; s < 2; s++) { int p = e[i][s], q = e[i][1 - s]; for (int j = 0; j < 4; j++) if (adjr[4 * p + j] < 0) { adjr[4 * p + j] = q; break; } }
        isb = calloc(4, 1); isb[0] = isb[1] = isb[3] = 1;
        pairs = xmalloc(sizeof(i32) * 32); for (int i = 0; i < 32; i++) pairs[i] = -1;
        srcs = xmalloc(sizeof(i32)); srcs[0] = 0; nsrc = 1;
        acc_t A = {0}; A.tid = 0; worker(&A);
        printf("{\"control\": \"4-cycle 0-1-2-3-0, boundary {0,1,3}, interior {2}, source 0\", \"sources_done\": %ld, \"interior_checks\": %ld, \"interior_local_maxima\": %ld}\n",
               A.sources, A.interior_checks, A.maxima);
        return 0;
    }
    for (int i = 4; i < argc; i++) { if (!strcmp(argv[i], "--convex")) do_convex = 1; if (!strcmp(argv[i], "--dump") && i + 1 < argc) dump = argv[i + 1]; }
    build(r + (do_convex ? 1 : 0), r);
    long nTr = nT_at[r]; nvr = nv_at[r];
    if (dump) {
        FILE *f = fopen(dump, "w");
        for (long t = 0; t < nTr; t++) fprintf(f, "%d %d %d %d %d %d\n", tiles[6*t], tiles[6*t+1], tiles[6*t+2], tiles[6*t+3], tiles[6*t+4], tiles[6*t+5]);
        fprintf(f, "B"); for (long i = 0; i < nb_r; i++) fprintf(f, " %d", bverts_r[i]); fprintf(f, "\n");
        fclose(f);
    }
    int ok4;
    adjr = make_adj(nTr, nvr, &ok4);
    if (do_convex) { int ok; nvr1 = nv_at[r + 1]; adjr1 = make_adj(nT_at[r + 1], nvr1, &ok); }
    /* structure: tile incidence counts, boundary, Euler, B1 */
    int *inc = calloc(nvr, sizeof(int));
    for (long t = 0; t < nTr; t++) for (int l = 0; l < 6; l++) inc[tiles[6 * t + l]]++;
    isb = calloc(nvr, 1);
    for (long i = 0; i < nb_r; i++) isb[bverts_r[i]] = 1;
    long nE2 = 0, bad_int = 0, bad_bnd = 0, B1 = 0, Vint = 0, isolated = 0;
    for (long v = 0; v < nvr; v++) {
        int deg = 0; for (int j = 0; j < 4; j++) deg += adjr[4 * v + j] >= 0;
        nE2 += deg; if (inc[v] == 0) isolated++;
        if (isb[v]) { if (inc[v] < 1 || inc[v] > 2) bad_bnd++; B1 += 3 - 2 * inc[v]; }
        else { if (inc[v] != 4) bad_int++; Vint++; }
    }
    B1 -= 2 * Vint;
    long E = nE2 / 2, chi = nvr - E + nTr;
    pairs = xmalloc(sizeof(i32) * 8 * nvr);
    int *pc = calloc(nvr, sizeof(int));
    for (long t = 0; t < nTr; t++) for (int l = 0; l < 6; l++) {
        i32 v = tiles[6 * t + l];
        if (pc[v] < 4) { pairs[8 * v + 2 * pc[v]] = tiles[6 * t + (l + 5) % 6]; pairs[8 * v + 2 * pc[v] + 1] = tiles[6 * t + (l + 1) % 6]; }
        pc[v]++;
    }
    /* sources */
    if (!strcmp(spec, "all")) { nsrc = nb_r; srcs = xmalloc(sizeof(i32) * nsrc); memcpy(srcs, bverts_r, sizeof(i32) * nsrc); }
    else if (!strcmp(spec, "allv")) { nsrc = nvr; srcs = xmalloc(sizeof(i32) * nsrc); for (long i = 0; i < nvr; i++) srcs[i] = i; }
    else if (!strncmp(spec, "sample:", 7)) {
        long N; unsigned long long seed; sscanf(spec + 7, "%ld:%llu", &N, &seed);
        rng_s = seed * 0x9E3779B97F4A7C15ULL + 1; if (N > nb_r) N = nb_r;
        i32 *perm = xmalloc(sizeof(i32) * nb_r); memcpy(perm, bverts_r, sizeof(i32) * nb_r);
        for (long i = 0; i < N; i++) { long j = i + (long)(xs() % (uint64_t)(nb_r - i)); i32 tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; }
        nsrc = N; srcs = perm;
    } else { fprintf(stderr, "bad spec\n"); return 2; }
    pthread_t *th = xmalloc(sizeof(pthread_t) * nthreads); acc_t *acc = calloc(nthreads, sizeof(acc_t));
    for (int i = 0; i < nthreads; i++) { acc[i].tid = i; pthread_create(&th[i], NULL, worker, &acc[i]); }
    acc_t T = {0};
    for (int i = 0; i < nthreads; i++) {
        pthread_join(th[i], NULL);
        T.sources += acc[i].sources; T.interior_checks += acc[i].interior_checks; T.maxima += acc[i].maxima;
        T.pred_gt2 += acc[i].pred_gt2; T.opp_pred += acc[i].opp_pred; T.succ_lt2 += acc[i].succ_lt2;
        T.conv_bad_sources += acc[i].conv_bad_sources; T.conv_bad_pairs += acc[i].conv_bad_pairs;
        for (int j = 0; j < 5; j++) T.hist_pred[j] += acc[i].hist_pred[j];
    }
    printf("{\"r\": %d, \"tiles\": %ld, \"vertices\": %ld, \"edges\": %ld, \"boundary_corners\": %ld, \"interior_corners\": %ld, "
           "\"euler\": %ld, \"interior_not_in_4_tiles\": %ld, \"boundary_not_in_1_or_2_tiles\": %ld, \"vertices_in_no_tile\": %ld, \"degree_overflow\": %d, \"B1_sum\": %ld, "
           "\"sources_spec\": \"%s\", \"sources_done\": %ld, \"sources_requested\": %ld, \"interior_checks\": %ld, \"interior_local_maxima\": %ld, "
           "\"pred_gt2\": %ld, \"opposite_predecessor_pairs\": %ld, \"succ_lt2\": %ld, \"pred_histogram\": [%ld, %ld, %ld, %ld, %ld], "
           "\"convexity_checked\": %d, \"convexity_mismatch_sources\": %ld, \"convexity_mismatch_pairs\": %ld, \"threads\": %d}\n",
           r, nTr, nvr, E, nb_r, Vint, chi, bad_int, bad_bnd, isolated, !ok4, B1, spec, T.sources, nsrc, T.interior_checks, T.maxima,
           T.pred_gt2, T.opp_pred, T.succ_lt2, T.hist_pred[0], T.hist_pred[1], T.hist_pred[2], T.hist_pred[3], T.hist_pred[4],
           do_convex, T.conv_bad_sources, T.conv_bad_pairs, nthreads);
    return 0;
}
