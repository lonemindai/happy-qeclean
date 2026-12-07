#!/usr/bin/env python3
"""lyndon_check.py - instrument check of the maximum principle that Bandelt-Chepoi's survey (Contemp. Math. 453,
2008, p. 29) attributes to Lyndon (1967): in a plane graph whose inner faces have length >= 6 and whose inner
vertices have degree >= 3, every shortest path extends to one ending on the outer face, i.e. no vertex off the
outer face is a local maximum of the distance from any vertex.  Tested on patches where PROOF.md's convexity
argument (Part B) does not apply:
  honeycomb: random simply connected polyhexes (flat {6,3}), all sources;
  hyper:     the {6,4} mosaic B_r with random boundary tiles removed (non-convex discs), all sources.
A vertex is on the outer face iff it lies on the outer boundary cycle; for these simply connected patches that is
iff it lies in fewer than q tiles (q = 3 honeycomb, q = 4 {6,4}).  Exact integer BFS.
usage: lyndon_check.py honeycomb|hyper N SEED"""
import json, os, random, sys
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wall3_rt as W


def bfs(adj, s):
    d = {s: 0}; q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    return d


def check(tiles, q):
    adj, cnt = {}, {}
    for T in tiles:
        for l in range(6):
            a, b = T[l], T[(l + 1) % 6]
            adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
        for c in T: cnt[c] = cnt.get(c, 0) + 1
    inner = [v for v in adj if cnt[v] == q]
    bnd3 = sum(1 for v in adj if q - 1 <= cnt[v] < q and q == 4)   # {6,4}: boundary corners in 3 tiles (PROOF B2 hypothesis fails)
    peaks = checks = 0
    for u in adj:
        d = bfs(adj, u)
        if len(d) != len(adj): return None   # disconnected: skip
        for v in inner:
            if v == u: continue
            checks += 1
            if all(d[w] <= d[v] for w in adj[v]): peaks += 1
    return dict(vertices=len(adj), inner=len(inner), checks=checks, peaks=peaks, bnd3=bnd3)


def euler_disc(tiles):
    E = set(); V = set()
    for T in tiles:
        for l in range(6): E.add(frozenset((T[l], T[(l + 1) % 6])))
        V.update(T)
    return len(V) - len(E) + len(tiles) == 1


def honeycomb(rng):
    # hexes in axial coords; corners of hex (a,b): 6 lattice points of the triangular dual, named by (a,b,k)
    def corners(a, b):   # canonical corner ids shared between neighbouring hexes
        # use the 6 surrounding triangle-lattice points: corner = (sum of 3 hex coords) representation
        pts = [((a, b), (a + 1, b), (a, b + 1)), ((a, b), (a, b + 1), (a - 1, b + 1)), ((a, b), (a - 1, b + 1), (a - 1, b)),
               ((a, b), (a - 1, b), (a, b - 1)), ((a, b), (a, b - 1), (a + 1, b - 1)), ((a, b), (a + 1, b - 1), (a + 1, b))]
        return [tuple(sorted(p)) for p in pts]
    dirs = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    S = {(0, 0)}; n = rng.randint(8, 60)
    while len(S) < n:
        a, b = rng.choice(sorted(S)); da, db = rng.choice(dirs); S.add((a + da, b + db))
    tiles = [corners(a, b) for (a, b) in sorted(S)]
    return tiles, 3


def hyper(rng):
    r = rng.choice([2, 3])
    tiles, bverts, nv = W.vertex_tiling(r)
    P = W.patch(r)
    outer = list(range(len(tiles) - (P["nT"] - W.patch(r - 1)["nT"]), len(tiles)))
    k = rng.randint(1, max(1, len(outer) // 3))
    for _ in range(50):
        drop = set(rng.sample(outer, k))
        T2 = [t for i, t in enumerate(tiles) if i not in drop]
        if euler_disc(T2): return T2, 4
    return tiles, 4


def main():
    kind, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); tot = dict(patches=0, skipped=0, checks=0, peaks=0, non_disc=0, patches_with_boundary_corner_in_3_tiles=0)
    for _ in range(N):
        tiles, q = (honeycomb if kind == "honeycomb" else hyper)(rng)
        if not euler_disc(tiles): tot["non_disc"] += 1; continue   # keep simply connected patches only
        r = check(tiles, q)
        if r is None: tot["skipped"] += 1; continue
        tot["patches"] += 1; tot["checks"] += r["checks"]; tot["peaks"] += r["peaks"]
        tot["patches_with_boundary_corner_in_3_tiles"] += r["bnd3"] > 0
    print(json.dumps(dict(kind=kind, requested=N, seed=seed, **tot)))


if __name__ == "__main__":
    main()
