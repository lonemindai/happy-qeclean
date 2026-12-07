#!/usr/bin/env python3
"""peel.py - bar 7 of ticket 20261127-einstein-wall3-nomax: test PLAN.md Route B (layer peeling).

For every contiguous boundary region A of the radius-R hexagon state (R = r+1):
  * L(A)  = the layer-R ring tiles with >= 3 of their outer (boundary) legs in A  ("peeled");
  * A'    = the radius-r boundary legs b whose EDGE tile (the ring tile glued to b) is in L(A);
  * record whether A' is a proper contiguous region of radius r (0 < |A'| < n_r, one cyclic run),
    empty, or full;
  * record whether  S(A) - S(A') == mincut(A) - mincut(A')   (S = exact GF(2) stabilizer entropy
    of the family state, mincut = skeleton distance between the region's end corners, which S0
    validated against max-flow; empty/full A' has S = mincut = 0).
Also tabulated (informative, not a bar): delta = mincut(A) - mincut(A') by the pair of END-TILE
CASES, to see whether delta is a local function of the two ends (what a Route-B induction needs).

End-tile case of an end of A = kind of the ring tile holding the extreme leg (V = vertex tile,
4 outer legs; E = edge tile, 3 outer legs) + how many of its outer legs are in A, e.g. "E2", "V3".
Special shapes: "single" (A inside one ring tile), "wrap" (A misses part of one ring tile only).

usage: peel.py <R> [--break T] [--out file.jsonl] [--verify-sets N]
  --break T : negative control, tile T of patch(R) gets three Bell pairs (S0's broken-tile control,
              wall3_rt conv "break-T"); patch(R-1) is left intact.
  --c       : radius >= 4: interval entropies of radius R from the C kernel gf2_intervals2.
Exact arithmetic throughout (python ints / GF(2)); no floating point.
"""
import json
import os
import random
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wall3_rt as W  # noqa: E402


def ring_structure(r):
    """ring tiles of layer r+1 in ring order: list of dict(kind, b (E only), st, sz) where
    st..st+sz-1 are the tile's outer-leg positions in bnd(r+1).  Mirrors wall3_rt.patch."""
    P = W.patch(r)
    tiles = []
    pos = 0
    for b, (t, l, k) in enumerate(P["bnd"]):
        if k == 1:
            tiles.append(dict(kind="V", b=None, st=pos, sz=4))
            pos += 4
        tiles.append(dict(kind="E", b=b, st=pos, sz=3))
        pos += 3
    return tiles, pos


def entropy_table(r, tens_of):
    """S(s, len) for all s, 1 <= len <= n-1 (pure python, r <= 3)."""
    P = W.patch(r)
    bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
    nb = len(bnd_legs)
    gens, _ = W.boundary_generators(P["nT"], P["internal"], bnd_legs, tens_of)
    assert len(gens) == nb, "not pure"
    cx, cz = W.columns(gens, nb)
    rows = [bytes(W.entropies_from_start(cx, cz, nb, s, nb - 1)) for s in range(nb)]
    return rows, nb, gens


def dist_table(r):
    tiles, bverts, adj = W.skeleton_dist(r)
    nb = len(bverts)
    out = []
    for s in range(nb):
        d = W.bfs(adj, bverts[s])
        out.append([d[bverts[(s + ln) % nb]] for ln in range(nb)])  # out[s][ln], ln=0 -> 0
    return out


def explicit_Aprime(ring, nb, s, ln):
    """slow reference: A' as a set, from per-tile counts."""
    A = set((s + j) % nb for j in range(ln))
    out = set()
    for t in ring:
        c = sum(1 for p in range(t["st"], t["st"] + t["sz"]) if p in A)
        if c >= 3 and t["kind"] == "E":
            out.add(t["b"])
    return out


def as_run(S, n):
    """cyclic run (start, len) of a set S of Z_n, or None if not one run; (0,0) empty, (0,n) full"""
    if not S:
        return (0, 0)
    if len(S) == n:
        return (0, n)
    starts = [x for x in S if (x - 1) % n not in S]
    if len(starts) != 1:
        return None
    return (starts[0], len(S))


def main():
    R = int(sys.argv[1])
    args = sys.argv[2:]
    brk = int(args[args.index("--break") + 1]) if "--break" in args else None
    out = args[args.index("--out") + 1] if "--out" in args else None
    nver = int(args[args.index("--verify-sets") + 1]) if "--verify-sets" in args else 0
    use_c = "--c" in args
    # variant (not the frozen bar-7 rule): end tiles are peeled at >= endthr outer legs in A
    # (endthr 2 = iterated greedy: a 2-leg end tile gains a third leg, its radial, once its
    # inward neighbour is peeled; only meaningful for regions spanning >= 3 ring tiles)
    endthr = int(args[args.index("--endthr") + 1]) if "--endthr" in args else 3
    r = R - 1
    t0 = time.time()
    base = W.tensor_rows(W.SIX_PERFECT)
    bell3 = W.tensor_rows(["XXIIII", "ZZIIII", "IIXXII", "IIZZII", "IIIIXX", "IIIIZZ"])
    tensR = (lambda t: bell3 if t == brk else base)
    ring, nbR = ring_structure(r)
    PR = W.patch(R)
    assert nbR == len(PR["bnd"])
    nTr = W.patch(r)["nT"]
    assert brk is None or brk >= nTr, "broken tile must be in the outer layer"
    # ring tile of each radius-R boundary position, consistency with patch(R)
    legtile = [None] * nbR
    for j, t in enumerate(ring):
        for p in range(t["st"], t["st"] + t["sz"]):
            legtile[p] = j
            assert PR["bnd"][p][0] == nTr + j
    m = len(ring)
    isE = [t["kind"] == "E" for t in ring]
    nextE = [None] * m
    prevE = [None] * m
    for j in range(2 * m - 1, -1, -1):
        nextE[j % m] = j % m if isE[j % m] else nextE[(j + 1) % m]
    for j in range(2 * m):
        prevE[j % m] = j % m if isE[j % m] else prevE[(j - 1) % m]
    nbr = len(W.patch(r)["bnd"])
    # tables at radius r
    Sr, nbr2, _ = entropy_table(r, lambda t: base)
    assert nbr2 == nbr
    Dr = dist_table(r)
    t1 = time.time()

    def Sr_of(run):
        s, ln = run
        return 0 if ln in (0, nbr) else Sr[s][ln - 1]

    def Dr_of(run):
        s, ln = run
        return 0 if ln in (0, nbr) else Dr[s][ln]

    def case(j, cnt):
        return ring[j]["kind"] + str(cnt)

    def analyse(s, ln):
        e = (s + ln - 1) % nbR
        j0, j1 = legtile[s], legtile[e]
        t0_, t1_ = ring[j0], ring[j1]
        if j0 == j1 and ln <= t0_["sz"] and e >= s:
            # inside one tile
            if ln >= 3:
                run_tiles = (j0, 1)
            else:
                run_tiles = (j0, 0)
            cases = ("single", case(j0, ln))
        elif j0 == j1:
            # wraps: all tiles full except j0, which misses nbR-ln legs
            cnt = t0_["sz"] - (nbR - ln)
            run_tiles = (0, m) if cnt >= 3 else ((j0 + 1) % m, m - 1)
            cases = ("wrap", case(j0, cnt))
        else:
            c0 = t0_["st"] + t0_["sz"] - s
            c1 = e - t1_["st"] + 1
            a = j0 if c0 >= endthr else (j0 + 1) % m
            span = (j1 - j0) % m + 1  # tiles touched
            ntil = span - (c0 < endthr) - (c1 < endthr)
            run_tiles = (a, max(ntil, 0))
            cases = (case(j0, c0), case(j1, c1))
        a, nt = run_tiles
        if nt == 0:
            Ap = (0, 0)
        elif nt == m:
            Ap = (0, nbr)
        else:
            fe = nextE[a]
            if (fe - a) % m >= nt:
                Ap = (0, 0)
            else:
                le = prevE[(a + nt - 1) % m]
                b0, b1 = ring[fe]["b"], ring[le]["b"]
                Ap = (b0, (b1 - b0) % nbr + 1)
        return Ap, cases

    # radius-R entropy rows
    gensR = None
    if not use_c:
        SR, nbR2, gensR = entropy_table(R, tensR)
        assert nbR2 == nbR

        def rows():
            for s in range(nbR):
                yield s, SR[s]
    else:
        P = PR
        bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
        gens, _ = W.boundary_generators(P["nT"], P["internal"], bnd_legs, tensR)
        assert len(gens) == nbR
        cx, cz = W.columns(gens, nbR)
        Wd = (nbR + 63) // 64
        tmpd = tempfile.mkdtemp(prefix="peel-")
        cfn = os.path.join(tmpd, "cols.bin")
        with open(cfn, "wb") as f:
            f.write(struct.pack("<QQ", nbR, Wd))
            for q in range(nbR):
                for col in (cx[q], cz[q]):
                    f.write(col.to_bytes(8 * Wd, "little"))
        del cx, cz, gens
        nproc = int(os.environ.get("PEEL_NPROC", "4"))
        procs, outs = [], []
        for ci in range(nproc):
            ch = list(range(ci, nbR, nproc))
            sfn = os.path.join(tmpd, f"starts{ci}.bin")
            with open(sfn, "wb") as f:
                f.write(struct.pack("<Q", len(ch)))
                for s in ch:
                    f.write(struct.pack("<Q", s))
            ofn = os.path.join(tmpd, f"out{ci}.txt")
            outs.append(ofn)
            procs.append(subprocess.Popen([os.path.join(HERE, "gf2_intervals2"), cfn, sfn, str(nbR - 1), ofn]))
        for p in procs:
            assert p.wait() == 0

        def rows():
            for ofn in outs:
                with open(ofn) as f:
                    for line in f:
                        assert line.endswith("\n")
                        xs = line.split()
                        assert len(xs) == nbR
                        yield int(xs[0]), [int(v) for v in xs[1:]]
    t2 = time.time()
    tiles, bverts, adj = W.skeleton_dist(R)
    stats = Counter()
    deltas = defaultdict(Counter)       # case pair -> Counter(delta)
    deltaS = defaultdict(Counter)
    deltas_big = defaultdict(Counter)   # |A'| >= 6 and n_r - |A'| >= 6, key = end cases
    deltas_bigk = defaultdict(Counter)  # same, key = end cases + k of A' end corners at radius r
    kr = [k for (t, l, k) in W.patch(r)["bnd"]]
    deltas_ctx = defaultdict(Counter)   # long regions, key = per end: case + kinds of the 2 ring tiles outward/inward
    fails = []
    fail_cases = Counter()
    rng = random.Random(2027)
    ver_targets = set(rng.sample(range(nbR * (nbR - 1)), min(nver, nbR * (nbR - 1)))) if nver > 0 else set()
    ver_done = ver_bad = 0
    starts_done = 0
    for s, Srow in rows():
        d = W.bfs(adj, bverts[s])
        for ln in range(1, nbR):
            S_A = Srow[ln - 1]
            c_A = d[bverts[(s + ln) % nbR]]
            Ap, cases = analyse(s, ln)
            if nver and (s * (nbR - 1) + ln - 1) in ver_targets or (nver < 0):
                ref = as_run(explicit_Aprime(ring, nbR, s, ln), nbr)
                ver_done += 1
                if ref is None or (ref[1] != Ap[1]) or (0 < Ap[1] < nbr and ref[0] != Ap[0]):
                    ver_bad += 1
            kind = "empty" if Ap[1] == 0 else ("full" if Ap[1] == nbr else "proper")
            stats["regions"] += 1
            stats["Aprime_" + kind] += 1
            S_Ap, c_Ap = Sr_of(Ap), Dr_of(Ap)
            ok = (S_A - S_Ap) == (c_A - c_Ap)
            stats["identity_holds" if ok else "identity_fails"] += 1
            stats["rt_R_holds" if S_A == c_A else "rt_R_fails"] += 1
            key = "|".join(cases)
            deltas[key][c_A - c_Ap] += 1
            deltaS[key][S_A - S_Ap] += 1
            if Ap[1] >= 6 and nbr - Ap[1] >= 6:
                deltas_big[key][c_A - c_Ap] += 1
                kk = "%s|k%d%d" % (key, kr[Ap[0]], kr[(Ap[0] + Ap[1]) % nbr])
                deltas_bigk[kk][c_A - c_Ap] += 1
                j0, j1 = legtile[s], legtile[(s + ln - 1) % nbR]
                ctx = "%s(%s%s/%s%s)|%s(%s%s/%s%s)" % (
                    cases[0], ring[(j0 - 2) % m]["kind"], ring[(j0 - 1) % m]["kind"], ring[(j0 + 1) % m]["kind"], ring[(j0 + 2) % m]["kind"],
                    cases[1], ring[(j1 + 2) % m]["kind"], ring[(j1 + 1) % m]["kind"], ring[(j1 - 1) % m]["kind"], ring[(j1 - 2) % m]["kind"])
                deltas_ctx[ctx][c_A - c_Ap] += 1
            if not ok:
                fail_cases[key] += 1
                if len(fails) < 40:
                    fails.append(dict(s=s, len=ln, S_A=S_A, cut_A=c_A, Aprime=Ap, S_Ap=S_Ap, cut_Ap=c_Ap, cases=key))
        starts_done += 1
    t3 = time.time()
    local = {k: dict(v) for k, v in sorted(deltas.items())}
    nonlocal_pairs = sorted(k for k, v in deltas.items() if len(v) > 1)
    res = dict(R=R, r=r, endthr=endthr, broken_tile=brk, boundary_legs_R=nbR, boundary_legs_r=nbr, ring_tiles=m,
               starts_done=starts_done, **stats,
               failing_case_pairs=dict(fail_cases), first_failures=fails,
               delta_cut_by_end_cases=local, end_case_pairs=len(local),
               end_case_pairs_with_more_than_one_delta=len(nonlocal_pairs),
               nonlocal_examples={k: dict(deltas[k]) for k in nonlocal_pairs[:12]},
               delta_S_equals_delta_cut_tables=(deltaS == deltas),
               long_regions=dict(regions=sum(sum(v.values()) for v in deltas_big.values()),
                                 case_pairs=len(deltas_big),
                                 case_pairs_more_than_one_delta=sum(1 for v in deltas_big.values() if len(v) > 1),
                                 table={k: dict(v) for k, v in sorted(deltas_big.items())}),
               long_regions_with_ring_context=dict(keys=len(deltas_ctx),
                                 keys_more_than_one_delta=sum(1 for v in deltas_ctx.values() if len(v) > 1),
                                 examples={k: dict(v) for k, v in sorted(deltas_ctx.items()) if len(v) > 1}),
               long_regions_with_corner_k=dict(keys=len(deltas_bigk),
                                 keys_more_than_one_delta=sum(1 for v in deltas_bigk.values() if len(v) > 1),
                                 examples={k: dict(v) for k, v in sorted(deltas_bigk.items()) if len(v) > 1}),
               fastpath_vs_explicit=dict(checked=ver_done, mismatches=ver_bad),
               engine="C gf2_intervals2" if use_c else "python",
               secs=dict(radius_r_tables=round(t1 - t0, 1), radius_R_entropy=round(t2 - t1, 1),
                         scan=round(t3 - t2, 1)))
    line = json.dumps(res)
    if out:
        with open(out, "a") as f:
            f.write(line + "\n")
    print(line, flush=True)


if __name__ == "__main__":
    main()
