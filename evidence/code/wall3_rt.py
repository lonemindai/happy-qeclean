#!/usr/bin/env python3
"""wall3_rt.py - falsification instrument for Wall-3 S0 (ticket 20261126-einstein-bf4d88d6-r4).

Checks  stabEntropy(A) = mincut(A)  for EVERY contiguous boundary region A of the holographic
hexagon state (HaPPY arXiv:1503.06237 Fig. 4a: {6,4} tiling, one 6-leg perfect tensor per
hexagon, every shared edge contracted) built layer by layer to radius r.

Construction (identical to the Lean definition HappyQEC/Tiling/Patch.lean, `patch r`):
  radius 0 = one hexagon; radius r+1 = radius r plus every hexagon sharing a VERTEX with it.
  The patch is kept as its list of boundary legs in cyclic (ccw) order, each tagged with
  k = number of patch tiles at the leg's start vertex (k in {1,2} for {6,4}).
  One step walks the boundary legs b = (tile t_b, leg l_b, k_b):
     if k_b == 1: a VERTEX tile V (touches the patch only at the start vertex of b),
     then always an EDGE tile E across b.
  Legs of new tiles (ccw):  E: 0 inward (glued to b), 1 left radial, 2,3,4 outer, 5 right radial
                            V: 0 right radial, 1 left radial, 2,3,4,5 outer
  consecutive ring tiles are glued right-radial -> next tile's leg 1 (cyclically).
  New boundary = outer legs in ring order; k of an outer leg's start vertex: first outer
  leg 2 (radial vertex, two new tiles), the others 1.

Independent cross-checks built in:
  * tiling: networkx graph isomorphism against the Poincare-disk reflection builder of
    tools/happy_rt.py (geometric, written for an earlier ticket) at r = 1, 2;
    vertex-level validity (every interior vertex has exactly 4 tiles, every internal edge
    is shared by exactly 2 tiles in opposite orientation, Euler characteristic 1);
  * min cut: (a) BFS distance in the patch's vertex/edge skeleton between the two boundary
    vertices bounding A (planar duality; HaPPY App. C uses this dual distance), (b) networkx
    max-flow on the tensor-network graph; (a) == (b) checked on every region at r <= 2 and
    on a sample at r = 3;
  * entropy: (a) incremental GF(2) column-space basis of the boundary check matrix
    (S(A) = rank(G|_A) - |A|, Fattal et al. quant-ph/0406168), (b) numpy row reduction
    (happy_rt.gf2_rank) on samples; parent's kernel-checked 13-tile network (Data.lean
    lists, the parent's own leg convention) reproduced: 1722/1722.
Everything exact (python ints as GF(2) bit vectors). No floating point anywhere.
"""
import json
import os
import random
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
WS_TOOLS = "/home/openclaw/.openclaw/workspace-einstein/tools"

FIVE_QUBIT = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
SIX_PERFECT = [s + "I" for s in FIVE_QUBIT] + ["XXXXXX", "ZZZZZZ"]  # HaPPY eq. (A.5)


# ------------------------------------------------------------------ leg-level patch
def patch(r):
    """returns dict(nT, internal=[(t1,l1,t2,l2)], bnd=[(t,l,k)], layer=[...])"""
    nT = 1
    internal = []
    bnd = [(0, l, 1) for l in range(6)]
    layer = [0]
    for rr in range(r):
        ring = []  # (kind, ...)
        new_int = []
        for (t, l, k) in bnd:
            if k == 1:
                ring.append("V")
            ring.append(("E", t, l))
        ids = list(range(nT, nT + len(ring)))
        newb = []
        for j, x in enumerate(ring):
            tid = ids[j]
            if x == "V":
                newb += [(tid, 2, 2), (tid, 3, 1), (tid, 4, 1), (tid, 5, 1)]
            else:
                _, t, l = x
                new_int.append((t, l, tid, 0))
                newb += [(tid, 2, 2), (tid, 3, 1), (tid, 4, 1)]
        m = len(ring)
        for j in range(m):
            right = 0 if ring[j] == "V" else 5
            new_int.append((ids[j], right, ids[(j + 1) % m], 1))
        internal += new_int
        bnd = newb
        nT += m
        layer += [rr + 1] * m
    return dict(nT=nT, internal=internal, bnd=bnd, layer=layer)


def counts_formula(r):
    a, b, T = 6, 0, 1
    for _ in range(r):
        T += 2 * a + b
        a, b = 5 * a + 2 * b, 2 * a + b
    return dict(n=a + b, ones=a, twos=b, tiles=T)


# ------------------------------------------------------------------ vertex-level realisation
def vertex_tiling(r):
    """same construction at the vertex level: tile vertex cycles (ccw); used to validate the
    leg-level patch (every leg = edge (c[l], c[l+1])) and for the skeleton min cut."""
    nv = 6
    tiles = [list(range(6))]
    bverts = list(range(6))  # boundary vertex cycle u_0..u_{n-1}; leg b = (u_b, u_{b+1})
    kcount = {v: 1 for v in bverts}
    for _ in range(r):
        m = len(bverts)
        # radial vertices: at u_i, q-k_i-1 of them
        rad = []
        for i in range(m):
            c = 4 - kcount[bverts[i]] - 1
            rad.append(list(range(nv, nv + c)))
            nv += c
        newb = []
        newk = {}
        for i in range(m):
            u = bverts[i]
            u1 = bverts[(i + 1) % m]
            nvt = 4 - kcount[u] - 2  # vertex tiles at u
            for j in range(1, nvt + 1):
                rj, rj1 = rad[i][j - 1], rad[i][j]
                F = list(range(nv, nv + 3)); nv += 3
                tiles.append([rj1, u, rj] + F)
                newb += [rj] + F
                newk[rj] = 2
                for f in F:
                    newk[f] = 1
            rl = rad[i][-1]
            rn = rad[(i + 1) % m][0]
            X = list(range(nv, nv + 2)); nv += 2
            tiles.append([u1, u, rl] + X + [rn])
            newb += [rl] + X
            newk[rl] = 2
            for x in X:
                newk[x] = 1
        bverts = newb
        kcount = newk
    return tiles, bverts, nv


def check_vertex_tiling(r, P):
    tiles, bverts, nv = vertex_tiling(r)
    assert len(tiles) == P["nT"]
    # leg-level data must be the edges of the vertex cycles
    edge_of = {}
    for t, c in enumerate(tiles):
        assert len(c) == 6
        for l in range(6):
            edge_of[(t, l)] = (c[l], c[(l + 1) % 6])
    for (t1, l1, t2, l2) in P["internal"]:
        a, b = edge_of[(t1, l1)]
        c, d = edge_of[(t2, l2)]
        assert (a, b) == (d, c), ("internal edge not shared in opposite orientation", t1, l1, t2, l2)
    for i, (t, l, k) in enumerate(P["bnd"]):
        a, b = edge_of[(t, l)]
        assert a == bverts[i] and b == bverts[(i + 1) % len(bverts)]
    # each undirected edge in <= 2 tiles; vertex degrees; Euler characteristic
    und = {}
    for (t, l), (a, b) in edge_of.items():
        und.setdefault(frozenset((a, b)), []).append((t, l))
    assert all(len(x) <= 2 for x in und.values())
    ninternal = sum(1 for x in und.values() if len(x) == 2)
    assert ninternal == len(P["internal"])
    tiles_at = {}
    for t, c in enumerate(tiles):
        for v in c:
            tiles_at[v] = tiles_at.get(v, 0) + 1
    bset = set(bverts)
    assert len(bset) == len(bverts), "boundary not simple"
    for v, k in tiles_at.items():
        if v in bset:
            assert 1 <= k <= 3
        else:
            assert k == 4, ("interior vertex degree", v, k)
    for i, (t, l, k) in enumerate(P["bnd"]):
        assert tiles_at[bverts[i]] == k
    V, E, F = len(tiles_at), len(und), len(tiles)
    assert V - E + F == 1, ("Euler", V, E, F)
    return dict(V=V, E=E, F=F, interior_vertices=V - len(bverts))


def iso_vs_geometric(r):
    """graph isomorphism of the tile adjacency multigraph (+ boundary-leg counts per tile)
    against the Poincare-disk builder of tools/happy_rt.py."""
    import networkx as nx
    sys.path.insert(0, WS_TOOLS)
    import happy_rt as H
    net, _ = H.build(6, 4, r)
    P = patch(r)

    def G_of(nT, internal, bcount):
        G = nx.MultiGraph()
        for t in range(nT):
            G.add_node(t, b=bcount.get(t, 0))
        for (t1, _, t2, _) in internal:
            G.add_edge(t1, t2)
        return G
    bc1 = {}
    for (t, l, k) in P["bnd"]:
        bc1[t] = bc1.get(t, 0) + 1
    bc2 = {}
    for (t, l) in net.boundary:
        bc2[t] = bc2.get(t, 0) + 1
    G1 = G_of(P["nT"], P["internal"], bc1)
    G2 = G_of(len(net.tiles), net.internal, bc2)
    iso = nx.is_isomorphic(G1, G2, node_match=lambda a, b: a["b"] == b["b"])
    return dict(tiles=(P["nT"], len(net.tiles)), internal=(len(P["internal"]), len(net.internal)),
                nb=(len(P["bnd"]), net.nb), isomorphic=bool(iso))


# ------------------------------------------------------------------ stabilizer contraction
def tensor_rows(gens):
    out = []
    for s in gens:
        x = z = 0
        for i, c in enumerate(s):
            if c in "XY":
                x |= 1 << i
            if c in "ZY":
                z |= 1 << i
        out.append((x, z))
    return out


def relabel(gens_xz, perm):
    """leg i of the tensor goes to position perm[i]"""
    out = []
    for (x, z) in gens_xz:
        X = Z = 0
        for i in range(6):
            if (x >> i) & 1:
                X |= 1 << perm[i]
            if (z >> i) & 1:
                Z |= 1 << perm[i]
        out.append((X, Z))
    return out


def boundary_generators(nT, internal, bnd_legs, tensor_of):
    """GF(2) contraction: keep products of tile stabilizers whose X and Z parts agree on both
    ends of every internal edge; restrict to the boundary.  Returns n generator pairs (x,z)
    over the n boundary legs, plus the rank of the kept group's boundary restriction.
    tensor_of(t) -> list of 6 (x,z) generators on legs 0..5."""
    nb = len(bnd_legs)
    bpos = {}
    for b, (t, l) in enumerate(bnd_legs):
        bpos[(t, l)] = b
    epos = {}
    for k, (t1, l1, t2, l2) in enumerate(internal):
        epos[(t1, l1)] = k
        epos[(t2, l2)] = k
    assert len(epos) == 2 * len(internal) and len(bpos) == nb
    assert len(epos) + nb == 6 * nT, "legs do not partition"
    rows = []
    for t in range(nT):
        for (x, z) in tensor_of(t):
            syn = 0
            bd = 0
            for l in range(6):
                xb, zb = (x >> l) & 1, (z >> l) & 1
                if (t, l) in bpos:
                    b = bpos[(t, l)]
                    if xb:
                        bd |= 1 << b
                    if zb:
                        bd |= 1 << (nb + b)
                else:
                    k = epos[(t, l)]
                    if xb:
                        syn ^= 1 << (2 * k)
                    if zb:
                        syn ^= 1 << (2 * k + 1)
            rows.append((syn, bd))
    # eliminate syndrome: incremental basis keyed by lowest syndrome bit
    piv = {}
    kept = []
    for (syn, bd) in rows:
        while syn:
            p = (syn & -syn).bit_length() - 1
            if p in piv:
                s2, b2 = piv[p]
                syn ^= s2
                bd ^= b2
            else:
                piv[p] = (syn, bd)
                break
        if not syn:
            kept.append(bd)
    # basis of boundary parts
    basis = {}
    for v in kept:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    gens = list(basis.values())
    mask = (1 << nb) - 1
    return [(g & mask, g >> nb) for g in gens], nb


def commute_all(gens):
    def sp(a, b):
        return (bin(a[0] & b[1]).count("1") + bin(a[1] & b[0]).count("1")) & 1
    return all(sp(a, b) == 0 for i, a in enumerate(gens) for b in gens[i + 1:])


def columns(gens, nb):
    """column vectors of the n x 2n check matrix: colX[q], colZ[q] as python ints over generators"""
    cx = [0] * nb
    cz = [0] * nb
    for i, (x, z) in enumerate(gens):
        bit = 1 << i
        xx = x
        while xx:
            q = (xx & -xx).bit_length() - 1
            cx[q] |= bit
            xx &= xx - 1
        zz = z
        while zz:
            q = (zz & -zz).bit_length() - 1
            cz[q] |= bit
            zz &= zz - 1
    return cx, cz


def entropies_from_start(cx, cz, nb, s, maxlen):
    """S([s, s+len)) for len = 1..maxlen via incremental GF(2) column basis."""
    basis = {}
    rank = 0
    out = []
    for j in range(maxlen):
        q = (s + j) % nb
        for v in (cx[q], cz[q]):
            while v:
                p = v.bit_length() - 1
                w = basis.get(p)
                if w is None:
                    basis[p] = v
                    rank += 1
                    break
                v ^= w
        out.append(rank - (j + 1))
    return out


# ------------------------------------------------------------------ min cut
def skeleton_dist(r):
    tiles, bverts, nv = vertex_tiling(r)
    adj = [set() for _ in range(nv)]
    for c in tiles:
        for l in range(6):
            a, b = c[l], c[(l + 1) % 6]
            adj[a].add(b)
            adj[b].add(a)
    adj = [list(x) for x in adj]
    return tiles, bverts, adj


def bfs(adj, src):
    d = [-1] * len(adj)
    d[src] = 0
    dq = deque([src])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if d[w] < 0:
                d[w] = d[u] + 1
                dq.append(w)
    return d


def maxflow_cut(nT, internal, bnd_tiles, A):
    import networkx as nx
    G = nx.Graph()

    def add(u, v):
        if G.has_edge(u, v):
            G[u][v]["capacity"] += 1
        else:
            G.add_edge(u, v, capacity=1)
    for (t1, _, t2, _) in internal:
        add(t1, t2)
    A = set(A)
    for b, t in enumerate(bnd_tiles):
        add(t, "S" if b in A else "T")
    return int(nx.maximum_flow_value(G, "S", "T"))


# ------------------------------------------------------------------ parent network
def parent_network():
    """Data.lean lists of the parent 5b4fd229 (kernel-checked RT, 1722 regions)."""
    import re
    src = open("/home/openclaw/.openclaw/workspace-einstein/happy-qec/HappyQEC/Data.lean").read()
    m = re.search(r"def internal : List \(Nat × Nat × Nat × Nat\) := \[(.*?)\]\n", src)
    internal = [tuple(int(v) for v in g) for g in re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", m.group(1))]
    m = re.search(r"def boundary : List \(Nat × Nat\) := \[(.*?)\]\n", src)
    boundary = [tuple(int(v) for v in g) for g in re.findall(r"\((\d+), (\d+)\)", m.group(1))]
    return internal, boundary


# ------------------------------------------------------------------ main checks
def rt_check(r, conv="family", seed=None, maxflow_all=False, maxflow_sample=0, numpy_sample=0, log=print):
    t0 = time.time()
    P = patch(r)
    nT, internal = P["nT"], P["internal"]
    bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
    nb = len(bnd_legs)
    base = tensor_rows(SIX_PERFECT)
    rng = random.Random(seed)
    if conv == "family":
        tens = [base] * nT
    elif conv == "random-dihedral":
        tens = []
        for t in range(nT):
            rot = rng.randrange(6)
            refl = rng.randrange(2)
            perm = [((i if not refl else (5 - i)) + rot) % 6 for i in range(6)]
            tens.append(relabel(base, perm))
    elif conv == "random-perm":
        tens = []
        for t in range(nT):
            perm = list(range(6))
            rng.shuffle(perm)
            tens.append(relabel(base, perm))
    elif conv.startswith("break-"):
        # negative control: tile t gets three Bell pairs on legs (0,1)(2,3)(4,5): NOT perfect
        bt = int(conv.split("-")[1])
        bell3 = tensor_rows(["XXIIII", "ZZIIII", "IIXXII", "IIZZII", "IIIIXX", "IIIIZZ"])
        tens = [bell3 if t == bt else base for t in range(nT)]
    else:
        raise ValueError(conv)
    gens, _ = boundary_generators(nT, internal, bnd_legs, lambda t: tens[t])
    pure = len(gens) == nb
    comm = commute_all(gens) if nb <= 300 else None
    t1 = time.time()
    # min cut via skeleton distance
    tiles, bverts, adj = skeleton_dist(r)
    dist = [bfs(adj, bverts[i]) for i in range(nb)]
    t2 = time.time()
    cx, cz = columns(gens, nb)
    half = nb // 2
    viol = []
    hold = 0
    above = 0
    total = 0
    # compact table: row s = bytes of S([s, s+ln)) for ln = 1..half (entropies < 256)
    rows_tab = []
    for s in range(nb):
        Ss = entropies_from_start(cx, cz, nb, s, half)
        assert max(Ss) < 256
        rows_tab.append(bytes(Ss))

    class _Tab:
        def __getitem__(self, key):
            s, ln = key
            return rows_tab[s][ln - 1]

        def values(self):
            for row in rows_tab:
                yield from row
    S_tab = _Tab()
    for s in range(nb):
        for ln in range(1, nb):
            if ln <= half:
                S = S_tab[(s, ln)]
            else:
                S = S_tab[((s + ln) % nb, nb - ln)]
            c = dist[s][bverts[(s + ln) % nb]]
            total += 1
            if S == c:
                hold += 1
            elif S > c:
                above += 1
                viol.append((s, ln, S, c))
            else:
                viol.append((s, ln, S, c))
    t3 = time.time()
    res = dict(r=r, conv=conv, seed=seed, tiles=nT, internal=len(internal), boundary_legs=nb,
               regions=total, rt_holds=hold, violations=len(viol), entropy_above_cut=above,
               first_violations=viol[:10], pure_state=pure, generators_commute=comm,
               max_entropy=max(S_tab.values()) if S_tab else 0,
               secs=dict(contract=round(t1 - t0, 2), mincut=round(t2 - t1, 2), entropy=round(t3 - t2, 2)))
    # cross-check min cut methods
    if maxflow_all or maxflow_sample:
        bnd_tiles = [t for (t, l) in bnd_legs]
        regs = [(s, ln) for s in range(nb) for ln in range(1, nb)]
        if not maxflow_all:
            regs = random.Random(1234).sample(regs, min(maxflow_sample, len(regs)))
        bad = 0
        for (s, ln) in regs:
            A = [(s + j) % nb for j in range(ln)]
            if maxflow_cut(nT, internal, bnd_tiles, A) != dist[s][bverts[(s + ln) % nb]]:
                bad += 1
        res["mincut_crosscheck"] = dict(regions=len(regs), mismatches=bad, all=bool(maxflow_all))
    if numpy_sample:
        sys.path.insert(0, WS_TOOLS)
        import happy_rt as H
        regs = random.Random(99).sample([(s, ln) for s in range(nb) for ln in range(1, nb)],
                                        min(numpy_sample, nb * (nb - 1)))
        bad = 0
        for (s, ln) in regs:
            A = [(s + j) % nb for j in range(ln)]
            S2 = H.stab_entropy(gens, nb, A)
            S1 = S_tab[(s, ln)] if ln <= half else S_tab[((s + ln) % nb, nb - ln)]
            bad += S1 != S2
        res["entropy_crosscheck_numpy"] = dict(regions=len(regs), mismatches=bad)
    return res


def parent_check():
    """the parent's own 13-tile network and leg convention (kernel-checked 1722/1722)."""
    internal, boundary = parent_network()
    nT = 13
    base = tensor_rows(SIX_PERFECT)
    gens, nb = boundary_generators(nT, internal, boundary, lambda t: base)
    cx, cz = columns(gens, nb)
    bnd_tiles = [t for (t, l) in boundary]
    hold = 0
    tot = 0
    for s in range(nb):
        Ss = entropies_from_start(cx, cz, nb, s, nb - 1)
        for ln in range(1, nb):
            A = [(s + j) % nb for j in range(ln)]
            c = maxflow_cut(nT, internal, bnd_tiles, A)
            tot += 1
            hold += Ss[ln - 1] == c
    return dict(network="parent Data.lean (5b4fd229)", regions=tot, rt_holds=hold, pure_state=len(gens) == nb)


def no_interior_max(r):
    """HaPPY App. C hypothesis: for every boundary vertex u, the skeleton distance from u has
    no local maximum at an interior vertex (every interior v has a neighbour farther from u)."""
    tiles, bverts, adj = skeleton_dist(r)
    bset = set(bverts)
    bad = 0
    examples = []
    for u in bverts:
        d = bfs(adj, u)
        for v in range(len(adj)):
            if v in bset:
                continue
            if all(d[w] <= d[v] for w in adj[v]):
                bad += 1
                if len(examples) < 5:
                    examples.append((u, v, d[v]))
    return dict(r=r, boundary_vertices=len(bverts), vertices=len(adj),
                interior_local_maxima=bad, examples=examples)


def isometry_order(r):
    """HaPPY Thm 1 style check: in ring order each tile has <= 3 legs glued to earlier tiles
    (so each tile is an isometry from its earlier legs; the contracted state is nonzero)."""
    P = patch(r)
    worst = 0
    nbr = {}
    for (t1, l1, t2, l2) in P["internal"]:
        nbr.setdefault(t1, []).append(t2)
        nbr.setdefault(t2, []).append(t1)
    for t in range(P["nT"]):
        earlier = sum(1 for u in nbr.get(t, []) if u < t)
        worst = max(worst, earlier)
    return dict(r=r, max_legs_to_earlier_tiles=worst, ok=worst <= 3)


def two_interval_scan(r, sample=None, seed=7):
    """regions with TWO components: is S = mincut? (expected to fail somewhere: HaPPY Fig. 7a)."""
    import itertools
    P = patch(r)
    nT, internal = P["nT"], P["internal"]
    bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
    nb = len(bnd_legs)
    base = tensor_rows(SIX_PERFECT)
    gens, _ = boundary_generators(nT, internal, bnd_legs, lambda t: base)
    sys.path.insert(0, WS_TOOLS)
    import happy_rt as H
    bnd_tiles = [t for (t, l) in bnd_legs]
    quads = itertools.combinations(range(nb), 4)
    if sample:
        rng = random.Random(seed)
        quads = [tuple(sorted(rng.sample(range(nb), 4))) for _ in range(sample)]
    tot = hold = 0
    ex = []
    cx, cz = columns(gens, nb)
    for (a, b, c, d) in quads:
        A = list(range(a, b)) + list(range(c, d))
        # rank via columns
        basis = {}
        rank = 0
        for q in A:
            for v in (cx[q], cz[q]):
                while v:
                    p = v.bit_length() - 1
                    w = basis.get(p)
                    if w is None:
                        basis[p] = v; rank += 1; break
                    v ^= w
        S = rank - len(A)
        mc = maxflow_cut(nT, internal, bnd_tiles, A)
        tot += 1
        if S == mc:
            hold += 1
        elif len(ex) < 5:
            ex.append(dict(A=[(a, b), (c, d)], S=S, mincut=mc))
    return dict(r=r, two_interval_regions=tot, rt_holds=hold, rt_fails=tot - hold, examples=ex,
                exhaustive=sample is None)


def export(r, path):
    P = patch(r)
    tiles, bverts, adj = skeleton_dist(r)
    json.dump(dict(r=r, nT=P["nT"], internal=P["internal"], bnd=P["bnd"]), open(path, "w"))


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "struct":
        for r in range(int(sys.argv[2]) + 1):
            P = patch(r)
            f = counts_formula(r)
            v = check_vertex_tiling(r, P)
            ks = [k for (_, _, k) in P["bnd"]]
            print(json.dumps(dict(r=r, tiles=P["nT"], internal=len(P["internal"]), boundary_legs=len(P["bnd"]),
                                  k1=ks.count(1), k2=ks.count(2), formula=f,
                                  formula_ok=(f["n"] == len(ks) and f["ones"] == ks.count(1) and f["tiles"] == P["nT"]),
                                  vertex_level=v)), flush=True)
    elif cmd == "iso":
        for r in [int(a) for a in sys.argv[2:]]:
            print(json.dumps(dict(r=r, **iso_vs_geometric(r))), flush=True)
    elif cmd == "rt":
        r = int(sys.argv[2])
        conv = sys.argv[3] if len(sys.argv) > 3 else "family"
        seed = int(sys.argv[4]) if len(sys.argv) > 4 else None
        mfa = os.environ.get("MAXFLOW_ALL") == "1"
        mfs = int(os.environ.get("MAXFLOW_SAMPLE", "0"))
        nps = int(os.environ.get("NUMPY_SAMPLE", "0"))
        print(json.dumps(rt_check(r, conv, seed, mfa, mfs, nps)), flush=True)
    elif cmd == "parent":
        print(json.dumps(parent_check()), flush=True)
    elif cmd == "nomax":
        for r in [int(a) for a in sys.argv[2:]]:
            print(json.dumps(no_interior_max(r)), flush=True)
    elif cmd == "isoorder":
        for r in [int(a) for a in sys.argv[2:]]:
            print(json.dumps(isometry_order(r)), flush=True)
    elif cmd == "two":
        r = int(sys.argv[2])
        smp = int(sys.argv[3]) if len(sys.argv) > 3 else None
        print(json.dumps(two_interval_scan(r, smp)), flush=True)
    elif cmd == "export":
        export(int(sys.argv[2]), sys.argv[3])


def two_interval_ties(r, draws, seed=11, tie=1):
    """two-component regions A = [p1,p2) u [p3,p4) chosen near a pairing tie
    (|(d12+d34) - (d23+d41)| <= tie, where residual regions can appear); entropy exact GF(2),
    min cut by networkx max-flow."""
    P = patch(r)
    nT, internal = P["nT"], P["internal"]
    bnd_legs = [(t, l) for (t, l, k) in P["bnd"]]
    nb = len(bnd_legs)
    base = tensor_rows(SIX_PERFECT)
    gens, _ = boundary_generators(nT, internal, bnd_legs, lambda t: base)
    cx, cz = columns(gens, nb)
    tiles, bverts, adj = skeleton_dist(r)
    D = [bfs(adj, bverts[i]) for i in range(nb)]
    bnd_tiles = [t for (t, l) in bnd_legs]
    rng = random.Random(seed)
    tot = hold = 0
    ex = []
    seen = set()
    for _ in range(draws):
        q = tuple(sorted(rng.sample(range(nb), 4)))
        if q in seen:
            continue
        seen.add(q)
        a, b, c, d = q
        if b - a < 1 or d - c < 1:
            continue
        s1 = D[a][bverts[b]] + D[c][bverts[d]]
        s2 = D[b][bverts[c]] + D[d][bverts[a]]
        if abs(s1 - s2) > tie:
            continue
        A = list(range(a, b)) + list(range(c, d))
        basis = {}
        rank = 0
        for qq in A:
            for v in (cx[qq], cz[qq]):
                while v:
                    p = v.bit_length() - 1
                    w = basis.get(p)
                    if w is None:
                        basis[p] = v; rank += 1; break
                    v ^= w
        S = rank - len(A)
        mc = maxflow_cut(nT, internal, bnd_tiles, A)
        tot += 1
        if S == mc:
            hold += 1
        elif len(ex) < 10:
            ex.append(dict(A=[(a, b), (c, d)], S=S, mincut=mc, pairings=(s1, s2)))
    return dict(r=r, draws=draws, near_tie_regions=tot, rt_holds=hold, rt_fails=tot - hold, examples=ex)


if __name__ == "__main__" and sys.argv[1] == "twotie":
    print(json.dumps(two_interval_ties(int(sys.argv[2]), int(sys.argv[3]))), flush=True)


def no_interior_max_sample(r, k, seed=5):
    """no_interior_max for k boundary sources drawn at random (seeded)."""
    tiles, bverts, adj = skeleton_dist(r)
    bset = set(bverts)
    srcs = sorted(random.Random(seed).sample(range(len(bverts)), k))
    bad = 0
    interior = [v for v in range(len(adj)) if v not in bset]
    for i in srcs:
        d = bfs(adj, bverts[i])
        for v in interior:
            if all(d[w] <= d[v] for w in adj[v]):
                bad += 1
    return dict(r=r, boundary_vertices=len(bverts), vertices=len(adj), sources_checked=k, seed=seed,
                interior_local_maxima=bad)


if __name__ == "__main__" and sys.argv[1] == "nomaxs":
    print(json.dumps(no_interior_max_sample(int(sys.argv[2]), int(sys.argv[3]))), flush=True)
