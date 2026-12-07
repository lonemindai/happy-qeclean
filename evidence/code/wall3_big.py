#!/usr/bin/env python3
"""wall3_big.py - radius >= 3 driver: Python builds the patch, contracts the network
(wall3_rt.boundary_generators, exact GF(2)) and computes min cuts (skeleton BFS); the C kernel
tools/gf2_intervals.c computes the interval entropies for the chosen starts (all lengths
1..nb-1 from each start).  Cross-validated against the pure-Python path at r = 2 and 3.

usage: wall3_big.py <r> <starts-spec> <nproc> <out.jsonl>
  (env W3_SPLIT=1: one shared column file, per-worker output files read after all workers
   finish; uses gf2_intervals2.  Default: the original pipe mode used for r = 2, 3, 4.)
  starts-spec: "all" | "every:K" (s % K == 0) | "range:A:B" | "random:N:SEED"
"""
import json
import os
import random
import struct
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wall3_rt as R  # noqa: E402


def main():
    r = int(sys.argv[1])
    spec = sys.argv[2]
    nproc = int(sys.argv[3])
    out = sys.argv[4]
    t0 = time.time()
    P = R.patch(r)
    bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
    nb = len(bnd_legs)
    base = R.tensor_rows(R.SIX_PERFECT)
    gens, _ = R.boundary_generators(P["nT"], P["internal"], bnd_legs, lambda t: base)
    assert len(gens) == nb, "not a pure state"
    cx, cz = R.columns(gens, nb)
    t1 = time.time()
    if spec == "all":
        starts = list(range(nb))
    elif spec.startswith("every:"):
        K = int(spec.split(":")[1])
        starts = [s for s in range(nb) if s % K == 0]
    elif spec.startswith("range:"):
        _, a, b = spec.split(":")
        starts = list(range(int(a), int(b)))
    elif spec.startswith("random:"):
        _, N, sd = spec.split(":")
        starts = sorted(random.Random(int(sd)).sample(range(nb), int(N)))
    W = (nb + 63) // 64
    tiles, bverts, adj = R.skeleton_dist(r)
    tmpd = tempfile.mkdtemp(prefix="w3big-")
    exe = os.path.join(HERE, "gf2_intervals")
    chunks = [starts[i::nproc] for i in range(nproc)]
    procs = []
    if os.environ.get("W3_SPLIT") == "1":
        cfn = os.path.join(tmpd, "cols.bin")
        with open(cfn, "wb") as f:
            f.write(struct.pack("<QQ", nb, W))
            for q in range(nb):
                for col in (cx[q], cz[q]):
                    f.write(col.to_bytes(8 * W, "little"))
        del cx, cz
        outs = []
        for ci, ch in enumerate(chunks):
            sfn = os.path.join(tmpd, f"starts{ci}.bin")
            with open(sfn, "wb") as f:
                f.write(struct.pack("<Q", len(ch)))
                for s in ch:
                    f.write(struct.pack("<Q", s))
            ofn = os.path.join(tmpd, f"out{ci}.txt")
            outs.append(ofn)
            procs.append(subprocess.Popen([os.path.join(HERE, "gf2_intervals2"), cfn, sfn, str(nb - 1), ofn]))
        for p in procs:
            assert p.wait() == 0
        lines = []
        for ofn in outs:
            lines += open(ofn).read().splitlines()
        procs = []
    for ci, ch in enumerate(chunks if os.environ.get("W3_SPLIT") != "1" else []):
        fn = os.path.join(tmpd, f"in{ci}.bin")
        with open(fn, "wb") as f:
            f.write(struct.pack("<QQ", nb, W))
            for q in range(nb):
                for col in (cx[q], cz[q]):
                    f.write(col.to_bytes(8 * W, "little"))
            f.write(struct.pack("<Q", len(ch)))
            for s in ch:
                f.write(struct.pack("<Q", s))
        procs.append(subprocess.Popen([exe, fn, str(nb - 1)], stdout=subprocess.PIPE, text=True))
    hold = viol = above = tot = 0
    ex = []
    maxS = 0
    done_starts = 0
    def all_lines():
        if os.environ.get("W3_SPLIT") == "1":
            yield from lines
        for p in procs:
            yield from p.stdout
    for line in all_lines():
        if True:
            xs = line.split()
            s = int(xs[0])
            d = R.bfs(adj, bverts[s])
            Ss = [int(v) for v in xs[1:]]
            assert len(Ss) == nb - 1
            for ln in range(1, nb):
                S = Ss[ln - 1]
                c = d[bverts[(s + ln) % nb]]
                tot += 1
                maxS = max(maxS, S)
                if S == c:
                    hold += 1
                else:
                    viol += 1
                    above += S > c
                    if len(ex) < 10:
                        ex.append((s, ln, S, c))
            done_starts += 1
    for p in procs:
        assert p.wait() == 0
    t2 = time.time()
    res = dict(r=r, conv="family", tiles=P["nT"], internal=len(P["internal"]), boundary_legs=nb,
               starts_spec=spec, starts=len(starts), starts_done=done_starts,
               regions=tot, rt_holds=hold, violations=viol, entropy_above_cut=above,
               first_violations=ex, max_entropy=maxS, engine="C gf2_intervals%s (all lengths per start)" % ("2 split" if os.environ.get("W3_SPLIT") == "1" else ""),
               secs=dict(contract=round(t1 - t0, 1), entropy_and_compare=round(t2 - t1, 1)), nproc=nproc)
    with open(out, "a") as f:
        f.write(json.dumps(res) + "\n")
    print(json.dumps(res))


if __name__ == "__main__":
    main()
