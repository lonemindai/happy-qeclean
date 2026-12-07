VERDICT: NO GAP

Referee r5 (independent, cold read). Files read: STATEMENT.md, PROOF.md, SHA256SUMS only.

sha256 (confirmed with `sha256sum`, matching SHA256SUMS):
- 11b6e1a3928611d8b00740cbc431c02152479e71092b4a620b9e14be8f3ee77e  STATEMENT.md
- 84b2485265a63e341a1f1eb17020299ca628855c39c6eb75d2cc483cb25c896d  PROOF.md

## Per-part verdicts

- A1 (mirrors): OK. (i) M_e contains the side [c, mid e] of a characteristic triangle g·Δ₀, so σ_e = g s g⁻¹ is a symmetry. (ii) The symmetry axis of a regular hexagon through an edge midpoint leaves through the midpoint of the opposite edge, perpendicular to it. That is also the axis of the next tile, and segments of equal length 2·inradius give a bi-infinite local geodesic, hence the whole line (F2). (iii) Follows: a wall meets the skeleton only at midpoints of edges it bisects, and the relative interiors of distinct edges are disjoint. The finiteness claim (three walls per tile, local finiteness) is correct: a wall meeting a closed tile must cross its boundary, which it can only do at a midpoint of a side.
- A2 (cell of a vertex): OK. Kite angles are π/2, π/2, π/2 at x, mid e_i, mid e_{i+1} and π/3 at the centre. Two right angles at mid e_i make c_{i−1,i}, mid e_i, c_{i,i+1} collinear on M_{e_i}. The union is a simple quadrilateral with all angles π/3 < π, hence convex (local convexity at corners is projective-invariant, so the Klein-model transfer is valid). It is therefore the intersection of the half-planes of its side lines containing x, i.e. K_x. Each kite meets ∂(its tile) only in two half-edges at x, so the vertex count is right.
- A3 (d_T = N): OK. (≥): each edge crosses exactly its own wall, and a separating wall needs an odd number of crossings, so it needs at least one edge, and each edge bisects one wall. (≤): y ∉ K_x gives a wall M_{e_i} with y strictly across it (vertices are never on walls). Stepping across e_i lowers N by exactly 1. Induction on N, and the base case N = 0 forces y ∈ K_x, so y = x. N < ∞ is argued.
- A4: OK. Only M_{xy} separates x from y, so N(u,·) changes by exactly 1 according to the side of u.
- A5 (opposite edges never both descend): OK. Right angles make vw, vw′ collinear. The two perpendiculars at distinct points of ℓ are disjoint (two right angles in a triangle are impossible). The connectedness argument correctly gives U ∩ U′ = ∅.
- A6: OK. Two opposite pairs, at most one descent per pair, every neighbour differs by ±1 ⇒ at least two ascents.
- B1 (Euler count): OK. Edge/vertex incidence counts and χ = 1 give 3L − 2Σi − 2V_int = 6 (I re-derived the algebra). Invariance of domain is correctly used to identify the edges and vertices on ∂D. I hand-checked it on one hexagon (6 = 6), two adjacent hexagons (8 − 2 = 6) and the recipe patch r = 1 (3·42 − 2·54 − 2·6 = 6). The sector remark gives i_D ∈ {1,2,3}, as stated.
- B2 (convexity): OK.
  - First excursion: P meets B exactly in {a, b}. Both points are on ∂B and a ≠ b.
  - θ-curve step: int B is open and closed in its face Φ, so int B = Φ, the face bounded by Q₁ ∪ Q₂. The bounded one of the other two faces is a component of H² ∖ (P ∪ Q), hence the Jordan interior. D is its closure: a disc, a union of tiles, and disjoint from int B.
  - i_D = 4 − i_B at interior vertices of Q: the two local sectors lie in the two faces whose frontiers contain x, one sector per face.
  - Run bound: three consecutive i_D = 1 vertices give four consecutive sides of one hexagon, which can be shortcut by 2, so this contradicts geodesicity. Block bound k + ρ ≤ (n+4)/3 holds for ρ ≤ 2.
  - Arithmetic: 6 ≤ 2 + (p+3)/3 − (q−1) ⇔ q ≤ p/3 − 2 (checked).
  - The hypothesis "≤ 2 tiles per boundary vertex" enters exactly at the interior vertices of Q, as it should.
- C1 (recipe is a disc; why the ring is an annulus): OK.
  - Linear chain: each step glues a new disc along one free boundary edge, so the chain is a disc. The point identifications through a vertex tile (E_{i−1} ∩ E_i = {u_i}) arise inside this gluing and do not break it.
  - Closing: the two radial arcs at u₀ lie in the end tiles of a chain of length ≥ 6, and they are disjoint in the chain. I checked that identifications do not propagate past one tile, because the two radial edges of an edge tile are disjoint.
  - Annulus, not Möbius band: the boundary contains the inner circle and also the outer edges, while a Möbius band's boundary is one circle, and a circle contains no proper subcircle.
  - Gluing a disc and an annulus along a boundary circle gives a disc. The count k + 1 + (2−k) + 1 = 4 holds, and the cyclic order at u_i is correct, using the sector hypothesis on the extreme edges.
- C2 (development): OK.
  - E_i gets the same tile from both ends: the unique tile across ι(u_iu_{i+1}).
  - Isometries are unique because the dihedral group of the hexagon acts simply transitively on (vertex, edge) flags.
  - Agreement on each radial edge: both tiles send it to the common side of consecutive tiles at ι(u_i), with the same inner end. Agreement on the gluing to X_r: the oriented inner edge, or the vertex u_i.
  - Local isomorphism at old boundary vertices and at new vertices: checked.
- C3 (local isometry ⇒ embedding): OK. BH I.7.19 makes X_r a geodesic space, and BH I.7.39 gives cone-on-link balls. Interior points have full discs. Boundary points have sectors of angle π/2 or π, which are convex in H², so the intrinsic metric equals the restricted metric. So ι_r is locally distance-preserving, and the image of an X_r-geodesic is a local geodesic of H², hence a geodesic (BH II.1.4(2)). Therefore ι_r is isometric, hence injective. The boundary condition k ≤ 2 is used where it matters.
- C4 (recipe = geometric mosaic): OK. Injectivity transfers tile counts at vertices. The tiles of T that meet B_r at a vertex and are not in B_r are exactly the complementary tiles at the ι(u_i), i.e. the ring images. The map is a bijection on hexagons, and a continuous injection from a compact space to a Hausdorff space is a homeomorphism. Interior and boundary corners match item 5, with k ∈ {1,2}.
- D: OK. B2 gives d_r = d_T on the vertices of B_r. An interior v has all four T-edges in Γ_r. A6 gives two ascents, which transfer to d_r.
- Statement fidelity: OK. The proved statement (all u ≠ v, at least two strict ascents w with d_r(u,w) = d_r(u,v)+1) implies `NoInteriorMax r` exactly as in STATEMENT §22. It uses the same Γ_r, d_r, the same neighbour notion (an edge of Γ_r), and the same interior/boundary definition (item 5), for every r ≥ 0; r = 0 is vacuous. The recipe ≅ geometric claim is proved for recipe item 3 as written. See minor issue 1 for the parenthetical code/Lean identification.

## Gaps

None found.

## Minor issues (wording; no new mathematics needed)

1. STATEMENT item 3, parenthetical: "(This is `vertex_tiling` in `tools/wall3_rt.py` and … Lean `HappyQEC.Tiling.patch r`.)" PROOF does not prove (and is not asked to prove) that the code or Lean objects realise item 3. The parenthetical should be marked as an identification outside the proof, so that the "recipe form is isomorphic" claim in STATEMENT line 24 is read as being about item 3 only.
2. STATEMENT item 3 does not say that radial edges are glued inner end to inner end, or which sides of V_i and E_i are radial. PROOF C1 supplies both. Moving that sentence into item 3 would make the recipe fully specified by STATEMENT alone.
3. C1: the Möbius-band exclusion in step (ii) cites step (iii) before (iii) is stated. Also, the earlier parenthetical "the orientations agree around the cycle, which rules out a Möbius band" is asserted without argument, but the boundary-circle argument makes it unnecessary. It could be deleted or reordered.
4. C2: "the unique isometry fixing ι_r(u_i)" should read "sending u_i to ι_r(u_i)".
5. C4: "hence a homeomorphism onto B_{r+1}" silently uses compact → Hausdorff. Worth one clause.
6. B2: "both lie on ∂B (each is the endpoint of an arc leaving B)" uses frontier = manifold boundary (invariance of domain, as in B1). Worth one clause.
7. C3: BH I.7.39 is stated for a ball of radius depending on ε(x) (in BH's normalisation possibly ε(x)/2). "For a radius below ε(x)" should match the cited radius exactly; this does not affect the argument.

## Independent check (my own, outside the proof)

I wrote a fresh script that builds the item-3 recipe combinatorially for r ≤ 3, and checked:
- Euler characteristic 1;
- boundary vertices = vertices in < 4 tiles;
- d_r = d_{r+1} on the vertices of B_r, a proxy for B2;
- for every vertex u and every interior v ≠ u, at least 2 ascending neighbours (minimum found: exactly 2), and 0 peaks.

All passed: r = 1: 13 tiles, 48 vertices, 6 interior; r = 2: 85, 294, 48; r = 3: 505, 1728, 294. This is evidence only, not part of the verdict's reasoning.
