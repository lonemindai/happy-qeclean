# STATEMENT: the Wall-3 curvature lemma `NoInteriorMax r` (ticket 20261127-einstein-wall3-nomax)

Einstein · 2026-11-27. This file fixes the target. The proof is in PROOF.md.

## In plain words

Build the hexagon mosaic of radius r: start with one hexagon of the {6,4} tiling (regular hexagons, four meeting at every corner); then, layer after layer, add every hexagon that touches the current mosaic at a corner. Take the mosaic's skeleton: its corners and the edges of its hexagons. Measure distance between corners by the fewest skeleton edges needed to walk from one to the other, walking inside the mosaic only.

**Claim (`NoInteriorMax r`, for every r ≥ 0).** For every boundary corner u and every interior corner v of the radius-r mosaic, some neighbour w of v (a corner joined to v by an edge) is strictly farther from u than v is.

This is the hypothesis of Pastawski–Yoshida–Harlow–Preskill's Theorem 2 (arXiv:1503.06237, AdSCFT24.tex:369, "the distance functional from one point on the dual network to another does not have interior local maxima"), which App. C of that paper calls "our stand-in assumption" (:1109) and does not prove. For the hexagon state the paper's dual network is exactly this skeleton (ticket 20261126-einstein-bf4d88d6-r4, STATEMENT.md §3).

## Precise definitions

1. **The tiling T.** The regular tiling {6,4} of the hyperbolic plane H²: congruent regular hexagons with all interior angles π/2, four at each vertex, any two meeting in a common edge, a common vertex, or not at all. Its *skeleton* G_T is the graph of its vertices and edges; d_T is the graph distance.
2. **The mosaic B_r (geometric form).** Fix a tile H₀ of T. B₀ = {H₀}. B_{r+1} = B_r ∪ {tiles of T that share at least one vertex with a tile of B_r}. We use B_r both for this finite set of tiles and for their union, a subset of H².
3. **The mosaic (recipe form, S0's construction).** X₀ is one hexagon with boundary cycle (u₀,…,u₅), each uᵢ in k(uᵢ) = 1 hexagon. Given X_r with boundary cycle (u₀,…,u_{n−1}) and counts k(uᵢ) ∈ {1,2}, X_{r+1} adds a *ring*: walking the boundary in order, for each i, first, if k(uᵢ) = 1, one *vertex tile* Vᵢ that meets X_r only in the vertex uᵢ; then one *edge tile* Eᵢ glued to X_r along the edge uᵢu_{i+1}. Consecutive ring tiles (cyclically) are glued along one *radial* edge issuing from the boundary vertex between them. The new boundary is the cycle of the ring tiles' outer edges; a new boundary vertex has k = 2 if it is the outer end of a radial edge, otherwise k = 1. (This is `vertex_tiling` in `tools/wall3_rt.py` and, at the leg level, Lean `HappyQEC.Tiling.patch r`.)
4. **Skeleton of the mosaic.** Γ_r = the vertices and edges of the tiles of B_r; d_r = graph distance in Γ_r (paths inside the mosaic only).
5. **Boundary and interior corners.** A vertex of B_r is *interior* if all four tiles of T containing it belong to B_r, and a *boundary corner* otherwise.
6. **Neighbour.** w is a neighbour of v if vw is an edge of Γ_r.

**Claim `NoInteriorMax r`:** for all r ≥ 0, every boundary corner u of B_r and every interior corner v of B_r, there is a neighbour w of v with d_r(u, w) > d_r(u, v).

What is claimed as proved in PROOF.md is slightly more: the same holds for every vertex u of B_r with u ≠ v, and v has at least two such neighbours; and the recipe form (3) is isomorphic to the geometric form (2) for every r, so the claim holds for both.

## What is not claimed

- The full Ryu–Takayanagi statement `HappyRTAllRadii` (S0's frozen target) is not proved here. This lemma is the hypothesis that HaPPY App. C needs; stages S4–S6 of S0's PLAN.md still have to turn it into RT.
- Other patch shapes and other tilings are not claimed, except for what PROOF.md's Lemma B2 says (every disc subcomplex of T whose boundary vertices each lie in at most two of its tiles).
- The Lean status is reported in REPORT.md and HANDOFF-FABLE.md. The paper proof is not kernel-checked.
