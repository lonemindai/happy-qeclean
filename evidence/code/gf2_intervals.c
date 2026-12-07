/* gf2_intervals.c - exact GF(2) interval entropies for a pure stabilizer state on a ring.
 * Ticket 20261126-einstein-bf4d88d6-r4 (Wall-3 S0).  Same algorithm as
 * wall3_rt.entropies_from_start (incremental column-space basis keyed by highest bit),
 * in C for radius 4.  Input file (little-endian uint64):
 *   nb, W, then 2*nb columns of W words (column 2q = X part of qubit q, 2q+1 = Z part,
 *   bit i of a column = generator i), then nstarts, then the starts.
 * Output (text, stdout): one line per start: "s S(1) S(2) ... S(maxlen)" with
 *   S(len) = rank(columns of qubits s..s+len-1 mod nb) - len.
 * usage: gf2_intervals <in.bin> <maxlen>
 * gf2_intervals2 variant (compile with -DSPLIT): usage gf2_intervals2 <cols.bin> <starts.bin> <maxlen> <out.txt>
 *   cols.bin = nb, W, columns;  starts.bin = nstarts, starts.  Output goes to out.txt.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int top_bit(const uint64_t *v, int top_word, int *tw) {
    for (int w = top_word; w >= 0; w--) {
        if (v[w]) { *tw = w; return w * 64 + 63 - __builtin_clzll(v[w]); }
    }
    *tw = -1;
    return -1;
}

int main(int argc, char **argv) {
#ifdef SPLIT
    if (argc < 5) { fprintf(stderr, "usage\n"); return 2; }
    long maxlen = atol(argv[3]);
    if (!freopen(argv[4], "w", stdout)) { perror("out"); return 2; }
#else
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    long maxlen = atol(argv[2]);
#endif
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("open"); return 2; }
    uint64_t nb, W;
    if (fread(&nb, 8, 1, f) != 1 || fread(&W, 8, 1, f) != 1) return 3;
    uint64_t *cols = malloc(sizeof(uint64_t) * 2 * nb * W);
    if (fread(cols, 8, 2 * nb * W, f) != 2 * nb * W) return 3;
    uint64_t ns;
#ifdef SPLIT
    fclose(f);
    f = fopen(argv[2], "rb");
    if (!f) { perror("starts"); return 2; }
#endif
    if (fread(&ns, 8, 1, f) != 1) return 3;
    uint64_t *starts = malloc(8 * ns);
    if (fread(starts, 8, ns, f) != ns) return 3;
    fclose(f);
    uint64_t nbits = nb; /* number of generators = nb (pure state) */
    uint64_t *basis = malloc(sizeof(uint64_t) * nbits * W);
    char *has = malloc(nbits);
    uint64_t *v = malloc(8 * W);
    for (uint64_t si = 0; si < ns; si++) {
        uint64_t s = starts[si];
        memset(has, 0, nbits);
        long rank = 0;
        printf("%llu", (unsigned long long)s);
        for (long j = 0; j < maxlen; j++) {
            uint64_t q = (s + j) % nb;
            for (int c = 0; c < 2; c++) {
                memcpy(v, cols + (2 * q + c) * W, 8 * W);
                int tw = (int)W - 1;
                for (;;) {
                    int p = top_bit(v, tw, &tw);
                    if (p < 0) break;
                    if (!has[p]) {
                        memcpy(basis + (uint64_t)p * W, v, 8 * W);
                        has[p] = 1;
                        rank++;
                        break;
                    }
                    const uint64_t *b = basis + (uint64_t)p * W;
                    for (int w = 0; w <= tw; w++) v[w] ^= b[w];
                }
            }
            printf(" %ld", rank - (j + 1));
        }
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
