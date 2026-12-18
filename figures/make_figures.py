#!/usr/bin/env python3
"""Figures for the HaPPY-on-QECLean paper (version 1.1.2).

Run from the repository root:  python3 figures/make_figures.py
Needs numpy and matplotlib. Writes figures/fig*.pdf (for the paper), figures/fig*.png (for the
README) and figures/CHECKS.txt (the checks below, with their results).

Every number drawn comes from files in this repository:
  * the 13-tile network (tiles, internal edges, the 42 boundary legs in cyclic order) is parsed
    from lean/HappyQEC/Data.lean, the data the Lean theorems are about;
  * minimum cuts are computed by the definition IsMinCut of lean/HappyQEC/MinCut.lean (all 2^13
    tile partitions), the greedy algorithm by Greedy.greedy of lean/HappyQEC/Greedy.lean
    (lowest-numbered absorbable tile first);
  * the radius counts are read from evidence/radius/struct_r0-6.jsonl.
The picture of the tiling is a Poincare-disk drawing of the regular {6,4} tiling (hexagons with
right-angled corners). The script checks that the drawing *is* that data: every internal edge of
Data.lean joins two drawn hexagons across a shared side, and consecutive boundary legs of
Data.lean are consecutive sides around the drawn patch. Tile counts of the drawn patches of
radius 0-3 are checked against struct_r0-6.jsonl, and the curvature-lemma panel is checked to
have no interior maximum, as evidence/nomax/nomax_runs.jsonl reports for radius 1.
The script exits 1 if any check fails.
"""
import cmath
import json
import math
import re
import sys
from collections import deque
from itertools import product
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, PathPatch
from matplotlib.path import Path as MPath
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures"
CHECKS = []

# ---- palette (validated reference palette; sequential = one hue light->dark) ----
INK, INK2, GRID = "#191919", "#666666", "#c2c2c2"
BLUE, BLUE_L, BLUE_D, ORANGE = "#257de0", "#cce3fd", "#0f4a96", "#f47230"
SEQ = ["#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]
TILE_FILL, TILE_EDGE = "#f3f3f3", "#8a8a8a"

plt.rcParams.update({
    "font.family": "serif", "font.serif": ["DejaVu Serif"], "mathtext.fontset": "dejavuserif",
    "font.size": 9, "axes.edgecolor": GRID, "axes.labelcolor": INK, "xtick.color": INK2,
    "ytick.color": INK2, "text.color": INK, "savefig.dpi": 200, "pdf.fonttype": 42,
})


def check(name, ok, detail=""):
    CHECKS.append((name, bool(ok), detail))


# ------------------------------------------------------------------ data from Lean
def lean_list(name):
    src = (ROOT / "lean/HappyQEC/Data.lean").read_text()
    m = re.search(r"def " + name + r" : List \([^)]*\) := \[(.*?)\]\n", src, re.S)
    return [tuple(int(x) for x in t.split(",")) for t in re.findall(r"\(([\d, ]+)\)", m.group(1))]


INTERNAL = lean_list("internal")      # (t1, l1, t2, l2)
BOUNDARY = lean_list("boundary")      # (t, l), position = index
NT, NB = 13, len(BOUNDARY)
check("Data.lean parsed: 18 internal edges, 42 boundary legs", len(INTERNAL) == 18 and NB == 42,
      f"{len(INTERNAL)} internal, {NB} boundary")


# ------------------------------------------------------------------ min cut / greedy (Lean defs)
def interval(s, n):
    return {(s + j) % NB for j in range(n)}


def legs():
    """the 60 legs of MinCut.cut: 42 boundary legs (end: tile, end: source/sink) + 18 internal"""
    return [("b", b) for b in range(NB)] + [("i", k) for k in range(len(INTERNAL))]


def cut_size(A, m):
    """legs cut by partition m (bit t = tile t on the source side); boundary legs in A hang on
    the source, the others on the sink"""
    c = 0
    for b, (t, _) in enumerate(BOUNDARY):
        c += ((m >> t) & 1) != (1 if b in A else 0)
    for (t1, _, t2, _) in INTERNAL:
        c += ((m >> t1) & 1) != ((m >> t2) & 1)
    return c


_S = np.array([[(m >> t) & 1 for t in range(NT)] for m in range(2 ** NT)], dtype=np.int8)
_INT_CUT = sum(np.abs(_S[:, t1] - _S[:, t2]) for (t1, _, t2, _) in INTERNAL).astype(int)
_BT = np.array([t for (t, _) in BOUNDARY])
_MC = {}


def min_cut(A):
    """IsMinCut: the least cut over all 2^13 partitions (vectorised cut_size), and a partition
    attaining it (the lowest-numbered one)"""
    k = frozenset(A)
    if k not in _MC:
        a = np.array([1 if b in A else 0 for b in range(NB)], dtype=np.int8)
        cuts = _INT_CUT + np.abs(_S[:, _BT] - a[None, :]).sum(axis=1)
        m = int(np.argmin(cuts))
        assert cut_size(A, m) == int(cuts[m])
        _MC[k] = (int(cuts[m]), m)
    return _MC[k]


def greedy(A):
    """Greedy.greedy: absorb the lowest-numbered tile with at least half of its legs held"""
    W, order = set(), []
    while True:
        for t in range(NT):
            if t in W:
                continue
            held = sum(1 for b, (bt, _) in enumerate(BOUNDARY) if bt == t and b in A)
            held += sum(1 for (a, _, c, _) in INTERNAL if a == t and c in W)
            held += sum(1 for (a, _, c, _) in INTERNAL if c == t and a in W)
            if 6 <= 2 * held:
                W.add(t); order.append(t)
                break
        else:
            return order


def greedy_cut(A, W):
    m = sum(1 << t for t in W)
    return cut_size(A, m)


# ------------------------------------------------------------------ {6,4} geometry
P, Q = 6, 4
R_HYP = math.acosh(1 / (math.tan(math.pi / P) * math.tan(math.pi / Q)))  # centre to corner
RV = math.tanh(R_HYP / 2)                                                  # in the disk


def circumcenter(a, b, c):
    ax, ay, bx, by, cx, cy = a.real, a.imag, b.real, b.imag, c.real, c.imag
    d = 2 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
    ux = ((ax * ax + ay * ay) * (by - cy) + (bx * bx + by * by) * (cy - ay) + (cx * cx + cy * cy) * (ay - by)) / d
    uy = ((ax * ax + ay * ay) * (cx - bx) + (bx * bx + by * by) * (ax - cx) + (cx * cx + cy * cy) * (bx - ax)) / d
    return complex(ux, uy)


def geodesic_circle(p, q):
    c = circumcenter(p, q, 1 / p.conjugate())
    return c, abs(c - p)


def reflect(z, p, q):
    c, r = geodesic_circle(p, q)
    return c + r * r / (z - c).conjugate()


def arc(p, q, n=24):
    c, r = geodesic_circle(p, q)
    a0, a1 = cmath.phase(p - c), cmath.phase(q - c)
    d = (a1 - a0 + math.pi) % (2 * math.pi) - math.pi
    return [c + r * cmath.exp(1j * (a0 + d * k / n)) for k in range(n + 1)]


def key(z):
    return (round(z.real, 7), round(z.imag, 7))


class Tile:
    def __init__(self, centre, corners):
        self.c, self.v = centre, corners  # corners in cyclic order; side e = (v[e], v[e+1])

    def side(self, e):
        return (self.v[e % 6], self.v[(e + 1) % 6])

    def neighbour(self, e):
        p, q = self.side(e)
        return Tile(reflect(self.c, p, q), [reflect(z, p, q) for z in self.v])


T0 = Tile(0j, [RV * cmath.exp(1j * (math.pi / 6 + k * math.pi / 3)) for k in range(6)])


def patch(radius):
    """radius-r patch: radius 0 is one tile; each layer adds every tile sharing a corner"""
    tiles = {key(T0.c): T0}
    for _ in range(radius):
        corners = {key(z) for t in tiles.values() for z in t.v}
        new = {}
        # tiles around a corner are reached by repeated side reflections from a tile at it
        queue = deque(tiles.values())
        seen = set(tiles)
        while queue:
            t = queue.popleft()
            for e in range(6):
                n = t.neighbour(e)
                k = key(n.c)
                if k in seen:
                    continue
                if any(key(z) in corners for z in n.v):
                    seen.add(k); new[k] = n; queue.append(n)
        tiles.update(new)
    return list(tiles.values())


def side_key(p, q):
    return frozenset((key(p), key(q)))


# ------------------------------------------------------------------ embed the Lean network
def embed_network():
    """Backtracking search for geometric tiles g(t) and leg maps (leg l -> side rot + o*l mod 6)
    such that every internal edge of Data.lean is a side shared by its two tiles and the 42
    boundary legs of Data.lean, in list order, are consecutive sides around the patch."""
    def sides_ok(t, r, o, G, lm):
        for (a, la, b, lb) in INTERNAL:
            for (x, lx, y, ly) in ((a, la, b, lb), (b, lb, a, la)):
                if x == t and y in lm:
                    ry, oy = lm[y]
                    if side_key(*G[t].side(r + o * lx)) != side_key(*G[y].side(ry + oy * ly)):
                        return False
        return True

    def place(t, G, lm):
        if t == NT:
            bsides = [G[bt].side(lm[bt][0] + lm[bt][1] * bl) for (bt, bl) in BOUNDARY]
            cyc = all(len(side_key(*bsides[b]) & side_key(*bsides[(b + 1) % NB])) == 1 for b in range(NB))
            distinct = len({key(g.c) for g in G.values()}) == NT
            return (dict(G), dict(lm), bsides) if cyc and distinct else None
        if t == 0:
            G[0] = T0
        else:
            e = next(((a, la, b, lb) for (a, la, b, lb) in INTERNAL
                      if (a == t and b in lm) or (b == t and a in lm)), None)
            if e is None:
                return None
            a, la, b, lb = e
            y, ly = (b, lb) if a == t else (a, la)
            G[t] = G[y].neighbour(lm[y][0] + lm[y][1] * ly)
        for r, o in product(range(6), (1, -1)):
            if sides_ok(t, r, o, G, lm):
                lm[t] = (r, o)
                res = place(t + 1, G, lm)
                if res:
                    return res
                del lm[t]
        del G[t]
        return None

    return place(0, {}, {})


# ------------------------------------------------------------------ drawing helpers
def tile_path(t):
    pts = []
    for e in range(6):
        pts += arc(*t.side(e))[:-1]
    pts.append(pts[0])
    codes = [MPath.MOVETO] + [MPath.LINETO] * (len(pts) - 2) + [MPath.CLOSEPOLY]
    return MPath([(z.real, z.imag) for z in pts], codes)


def draw_tile(ax, t, fc=TILE_FILL, ec=TILE_EDGE, lw=0.6, z=1):
    ax.add_patch(PathPatch(tile_path(t), fc=fc, ec=ec, lw=lw, zorder=z))


def disk(ax, lim=1.02):
    ax.add_patch(Circle((0, 0), 1, fc="none", ec=GRID, lw=0.6, zorder=0))
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect("equal"); ax.axis("off")


def side_mid(p, q):
    a = arc(p, q, 2)
    return a[1]


def outward(z, t):
    d = z - t.c
    return d / abs(d)


def boundary_leg(ax, t, p, q, color=INK2, lw=0.7, length=0.06):
    m = side_mid(p, q); u = outward(m, t)
    ax.plot([m.real, (m + length * u).real], [m.imag, (m + length * u).imag], color=color, lw=lw,
            solid_capstyle="round", zorder=4)
    return m, u


def save(fig, name):
    fig.savefig(OUT / f"{name}.pdf", bbox_inches="tight", pad_inches=0.02, metadata={"CreationDate": None})  # reproducible bytes
    fig.savefig(OUT / f"{name}.png", bbox_inches="tight", pad_inches=0.05, dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ figure 1: the network
def fig_network(G, lm, bsides):
    fig, ax = plt.subplots(figsize=(4.6, 4.6))
    for t in range(NT):
        draw_tile(ax, G[t])
    for (t1, l1, t2, l2) in INTERNAL:   # tensor-network edges: tile centre to tile centre
        a, b = G[t1].c, G[t2].c
        ax.plot([a.real, b.real], [a.imag, b.imag], color=BLUE, lw=1.4, zorder=3, solid_capstyle="round")
    for b, (p, q) in enumerate(bsides):
        t = BOUNDARY[b][0]
        m, u = boundary_leg(ax, G[t], p, q, color=BLUE, lw=1.0, length=0.05)
        if b % 3 == 0:
            z = m + 0.105 * u
            ax.text(z.real, z.imag, str(b), ha="center", va="center", fontsize=6.5, color=INK2)
    for t in range(NT):
        z = G[t].c
        ax.add_patch(Circle((z.real, z.imag), 0.035 if t else 0.05, fc=BLUE, ec="white", lw=0.8, zorder=5))
        # label clear of the edges: tile 0 below, ring 1 radially outward, ring 2 sideways
        off = complex(0, -0.1) if t == 0 else (0.1 * z / abs(z) if t <= 6 else 0.09j * z / abs(z))
        ax.text((z + off).real, (z + off).imag, str(t), ha="center", va="center", fontsize=7.5, zorder=6)
    disk(ax, 1.05)
    save(fig, "fig1-network")


# ------------------------------------------------------------------ figure 2: regions, min cuts
def draw_region(ax, G, bsides, A, src_tiles, cut_internal, title):
    for t in range(NT):
        draw_tile(ax, G[t], fc=BLUE_L if t in src_tiles else TILE_FILL)
    for b, (p, q) in enumerate(bsides):
        t = BOUNDARY[b][0]
        inA = b in A
        cut = inA != (t in src_tiles)
        m, u = boundary_leg(ax, G[t], p, q, color=BLUE if inA else GRID, lw=1.6 if inA else 0.8, length=0.07)
        if cut:
            ax.plot([m.real], [m.imag], marker="o", ms=4.5, color=ORANGE, mec="white", mew=0.6, zorder=6)
    for (t1, l1, t2, l2) in INTERNAL:
        if (t1 in src_tiles) != (t2 in src_tiles):
            r, o = cut_internal[(t1, l1)]
            p, q = G[t1].side(r + o * l1)
            pts = arc(p, q)
            ax.plot([z.real for z in pts], [z.imag for z in pts], color=ORANGE, lw=2.4, zorder=5,
                    solid_capstyle="round")
    disk(ax, 1.08)
    ax.set_title(title, fontsize=8.5, pad=2)


def fig_regions(G, lm, bsides):
    side_of = {(t1, l1): lm[t1] for (t1, l1, t2, l2) in INTERNAL}
    # all 1722 contiguous regions: minimum cut by the definition (2^13 partitions each)
    M = np.zeros((NB - 1, NB), dtype=int)
    iso = 0
    for s in range(NB):
        for n in range(1, NB):
            c, _ = min_cut(interval(s, n))
            M[n - 1, s] = c
            iso += c == n
    check("isometric regions (min cut = |A|): 210 of 1722, as net_isometric_count", iso == 210, f"{iso}")
    check("complement symmetry: min cut of A equals min cut of its complement",
          all(M[n - 1, s] == M[NB - n - 1, (s + n) % NB] for s in range(NB) for n in range(1, NB)))

    fig = plt.figure(figsize=(6.6, 3.2))
    axs = [fig.add_axes([0.0, 0.02, 0.33, 0.9]), fig.add_axes([0.33, 0.02, 0.33, 0.9])]
    for ax, (s, n) in zip(axs, [(0, 6), (36, 21)]):
        A = interval(s, n)
        c, m = min_cut(A)
        src = {t for t in range(NT) if (m >> t) & 1}
        draw_region(ax, G, bsides, A, src, side_of,
                    f"legs {s}..{(s + n - 1) % NB}: |A| = {n}, min cut = {c}")
    ax = fig.add_axes([0.73, 0.16, 0.25, 0.72])
    im = ax.imshow(M, origin="lower", aspect="auto", cmap=matplotlib.colors.LinearSegmentedColormap.from_list("seq", SEQ),
                   extent=(-0.5, NB - 0.5, 0.5, NB - 0.5), interpolation="nearest")
    ax.set_xlabel("first leg $s$"); ax.set_ylabel("region length $|A|$")
    ax.set_xticks([0, 14, 28, 41]); ax.set_yticks([1, 11, 21, 31, 41])
    cb = fig.colorbar(im, ax=ax, fraction=0.08, pad=0.04)
    cb.set_label("minimum cut", fontsize=8); cb.outline.set_visible(False)
    ax.set_title("all 1722 regions", fontsize=8.5, pad=2)
    save(fig, "fig2-regions-mincut")
    return M


# ------------------------------------------------------------------ figure 4: radius growth
def fig_radius():
    rows = [json.loads(l) for l in (ROOT / "evidence/radius/struct_r0-6.jsonl").read_text().splitlines() if l.strip()]
    rows = [r for r in rows if "r" in r]
    drawn = {}
    for r in range(4):
        P_r = patch(r)
        drawn[r] = len(P_r)
    for r in range(4):
        want = next(x["tiles"] for x in rows if x["r"] == r)
        check(f"drawn radius-{r} patch has {want} tiles (struct_r0-6.jsonl)", drawn[r] == want, f"drawn {drawn[r]}")
    fig = plt.figure(figsize=(6.6, 3.1))
    ax = fig.add_axes([0.0, 0.1, 0.46, 0.88])
    layer = {}
    for r in range(4):
        for t in patch(r):
            layer.setdefault(key(t.c), (r, t))
    cols = ["#0e3d7e", "#2370cd", "#6aabf1", "#cce3fd"]
    for k, (r, t) in sorted(layer.items(), key=lambda kv: -kv[1][0]):
        draw_tile(ax, t, fc=cols[r], ec="white", lw=0.35 if r == 3 else 0.6)
    disk(ax, 1.01)
    for r, lab in [(0, "radius 0"), (1, "radius 1"), (2, "radius 2"), (3, "radius 3")]:
        ax.add_patch(plt.Rectangle((0, 0), 0, 0, fc=cols[r], label=lab))
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, 0.0), ncol=4, fontsize=7, frameon=False, handlelength=1.0, columnspacing=1.0)
    ax2 = fig.add_axes([0.58, 0.17, 0.40, 0.75])
    rs = [x["r"] for x in rows]
    tiles = [x["tiles"] for x in rows]
    legs_ = [x["boundary_legs"] for x in rows]
    ax2.semilogy(rs, legs_, "-o", color=BLUE, lw=2, ms=5, mec="white", mew=0.8)
    ax2.semilogy(rs, tiles, "-o", color=ORANGE, lw=2, ms=5, mec="white", mew=0.8)
    ax2.text(rs[-1] + 0.25, legs_[-1], "boundary\nlegs $b_r$", color=INK, ha="left", va="center", fontsize=8)
    ax2.text(rs[-1] + 0.25, tiles[-1], "tiles", color=INK, ha="left", va="center", fontsize=8)
    for r, b in zip(rs, legs_):
        if r in (0, 1, 2):
            ax2.annotate(f"{b:,}", (r, b), textcoords="offset points", xytext=(0, 8), fontsize=7, color=INK2, ha="center")
    ax2.set_xlim(-0.4, rs[-1] + 1.6)
    ax2.set_xlabel("radius $r$"); ax2.set_xticks(rs)
    ax2.grid(axis="y", color="#e7e7e7", lw=0.5); ax2.set_axisbelow(True)
    for sp in ("top", "right"):
        ax2.spines[sp].set_visible(False)
    ratio = legs_[-1] / legs_[-2]
    ax2.set_title("growth by radius (log scale)", fontsize=8.5, pad=4)
    rec = all(legs_[i + 2] + legs_[i] == 6 * legs_[i + 1] for i in range(len(legs_) - 2))
    check("struct_r0-6.jsonl boundary legs obey b_{r+2}+b_r = 6 b_{r+1} (bLen_rec)", rec, str(legs_))
    check("b_6/b_5 near 3+2*sqrt2", abs(ratio - (3 + 2 * math.sqrt(2))) < 1e-3, f"{ratio:.6f}")
    save(fig, "fig4-radius-growth")


# ------------------------------------------------------------------ figure 3: greedy + curvature
def fig_greedy_curvature(G, lm, bsides):
    # greedy panel: the region of length <= 21 whose greedy run absorbs the most tiles
    best = None
    for s in range(NB):
        for n in range(1, 22):
            A = interval(s, n)
            W = greedy(A)
            if best is None or len(W) > len(best[2]):
                best = (s, n, W)
    allok = True
    for s in range(NB):
        for n in range(1, NB):
            A = interval(s, n)
            if greedy_cut(A, greedy(A)) != min_cut(A)[0]:
                allok = False
    check("greedy cut = minimum cut on all 1722 regions (greedy_eq_mincut)", allok)
    s, n, W = best
    A = interval(s, n)
    fig = plt.figure(figsize=(6.6, 3.3))
    ax = fig.add_axes([0.0, 0.0, 0.48, 0.92])
    steps = {t: i for i, t in enumerate(W)}
    shades = matplotlib.colors.LinearSegmentedColormap.from_list("seq", SEQ[1:])
    for t in range(NT):
        fc = shades(steps[t] / max(1, len(W) - 1)) if t in steps else TILE_FILL
        draw_tile(ax, G[t], fc=fc)
        if t in steps:
            z = G[t].c
            ax.text(z.real, z.imag, str(steps[t] + 1), ha="center", va="center", fontsize=8,
                    color="white" if steps[t] >= len(W) / 2 else INK, zorder=7, fontweight="bold")
    side_of = {(t1, l1): lm[t1] for (t1, l1, t2, l2) in INTERNAL}
    src = set(W)
    for b, (p, q) in enumerate(bsides):
        t = BOUNDARY[b][0]
        inA = b in A
        m, u = boundary_leg(ax, G[t], p, q, color=BLUE if inA else GRID, lw=1.6 if inA else 0.8, length=0.07)
        if inA != (t in src):
            ax.plot([m.real], [m.imag], marker="o", ms=4.5, color=ORANGE, mec="white", mew=0.6, zorder=6)
    for (t1, l1, t2, l2) in INTERNAL:
        if (t1 in src) != (t2 in src):
            r, o = side_of[(t1, l1)]
            pts = arc(*G[t1].side(r + o * l1))
            ax.plot([z.real for z in pts], [z.imag for z in pts], color=ORANGE, lw=2.4, zorder=5)
    disk(ax, 1.08)
    gc = greedy_cut(A, W)
    ax.set_title(f"greedy on legs {s}..{(s + n - 1) % NB}: {len(W)} tiles absorbed, cut = {gc}", fontsize=8.5, pad=2)
    check(f"figure-3 greedy region (legs {s}..{(s + n - 1) % NB}) cut equals its minimum cut",
          gc == min_cut(A)[0], f"greedy {gc}, min {min_cut(A)[0]}")

    # curvature panel: corner-level mosaic of the radius-1 patch, distance from a boundary corner
    tiles = [G[t] for t in range(NT)]
    adj = {}
    for t in tiles:
        for e in range(6):
            p, q = t.side(e)
            adj.setdefault(key(p), set()).add(key(q)); adj.setdefault(key(q), set()).add(key(p))
    pos = {key(z): z for t in tiles for z in t.v}
    count = {}
    for t in tiles:
        for z in t.v:
            count[key(z)] = count.get(key(z), 0) + 1
    interior = {k for k, c in count.items() if c == 4}
    bcorners = [k for k in pos if k not in interior]
    check("corner mosaic of radius 1: 48 corners, 60 sides, 6 interior corners (struct_r0-6.jsonl)",
          len(pos) == 48 and sum(len(v) for v in adj.values()) // 2 == 60 and len(interior) == 6,
          f"V={len(pos)} E={sum(len(v) for v in adj.values()) // 2} interior={len(interior)}")

    def bfs(u):
        d = {u: 0}; qu = deque([u])
        while qu:
            x = qu.popleft()
            for y in adj[x]:
                if y not in d:
                    d[y] = d[x] + 1; qu.append(y)
        return d
    peaks = sum(1 for u in bcorners for v in interior
                if all(bfs(u)[w] <= bfs(u)[v] for w in adj[v]))
    check("NoInteriorMax at radius 1: no interior corner is a local maximum of distance from any boundary corner",
          peaks == 0, f"{len(bcorners)} boundary corners x {len(interior)} interior corners, peaks {peaks}")
    u = min(bcorners, key=lambda k: (-pos[k].real, abs(pos[k].imag)))
    d = bfs(u)
    ax = fig.add_axes([0.52, 0.0, 0.48, 0.92])
    for t in tiles:
        draw_tile(ax, t, fc="#fafafa", ec="#d0d0d0", lw=0.5)
    for a, nb in adj.items():
        for b in nb:
            if a < b:
                pts = arc(pos[a], pos[b], 12)
                ax.plot([z.real for z in pts], [z.imag for z in pts], color="#b5b5b5", lw=0.7, zorder=2)
    dmax = max(d.values())
    seq = matplotlib.colors.LinearSegmentedColormap.from_list("seq", SEQ)
    for k, z in pos.items():
        ax.plot([z.real], [z.imag], "o", ms=6.5 if k in interior else 4.5,
                color=seq(d[k] / dmax), mec=INK if k in interior else "white", mew=0.9 if k in interior else 0.5, zorder=4)
    for v in interior:   # arrow from each interior corner to a strictly farther neighbour
        w = max(adj[v], key=lambda y: (d[y], -abs(pos[y] - pos[v])))
        a, b = pos[v], pos[w]
        ax.annotate("", xy=(a.real + 0.75 * (b - a).real, a.imag + 0.75 * (b - a).imag), xytext=(a.real, a.imag),
                    arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=1.3, mutation_scale=8), zorder=6)
    zu = pos[u]
    ax.plot([zu.real], [zu.imag], marker="*", ms=11, color=ORANGE, mec=INK, mew=0.5, zorder=7)
    ax.text(zu.real - 0.05, zu.imag, "$u$", ha="right", va="center", fontsize=9)
    disk(ax, 1.08)
    ax.set_title("distance from boundary corner $u$", fontsize=8.5, pad=2)
    cax = fig.add_axes([0.975, 0.22, 0.012, 0.5])
    cb = fig.colorbar(matplotlib.cm.ScalarMappable(norm=matplotlib.colors.Normalize(0, dmax), cmap=seq),
                      cax=cax, orientation="vertical", ticks=range(0, dmax + 1, 2))
    cb.outline.set_visible(False); cb.ax.tick_params(labelsize=7, length=2)
    save(fig, "fig3-greedy-curvature")
    return s, n, W


def main():
    OUT.mkdir(exist_ok=True)
    emb = embed_network()
    check("Data.lean network embeds in the {6,4} tiling (internal edges = shared sides; boundary legs in cyclic order)",
          emb is not None)
    if emb is None:
        report(); sys.exit(1)
    G, lm, bsides = emb
    fig_network(G, lm, bsides)
    fig_regions(G, lm, bsides)
    fig_radius()
    s, n, W = fig_greedy_curvature(G, lm, bsides)
    report(extra=f"figure-3 greedy region: legs {s}..{(s + n - 1) % NB} (|A| = {n}), absorption order {W}")
    sys.exit(0 if all(ok for _, ok, _ in CHECKS) else 1)


def report(extra=""):
    lines = [f"{'PASS' if ok else 'FAIL'}  {name}" + (f"  [{d}]" if d else "") for name, ok, d in CHECKS]
    if extra:
        lines.append(extra)
    lines.append(f"checks: {sum(ok for _, ok, _ in CHECKS)} of {len(CHECKS)} pass")
    (OUT / "CHECKS.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
