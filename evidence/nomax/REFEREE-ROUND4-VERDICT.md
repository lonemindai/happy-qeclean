VERDICT: NO GAP

Referee: independent cold read (round 4), 2026-11-27. Files read: STATEMENT.md, PROOF.md, SHA256SUMS only.

sha256 (confirmed with sha256sum, matching SHA256SUMS):
- 11b6e1a3928611d8b00740cbc431c02152479e71092b4a620b9e14be8f3ee77e  STATEMENT.md
- 4b433a4746b413b47640a13dd53bce49acb54162cff3e39aa05eaf6903a9bb47  PROOF.md

## Per-part verdicts

- A1 — OK. (i) The characteristic triangle (c, mid e, endpoint) is g·Δ₀; g keeps point types, so the side [c, mid e] goes to the matching side of Δ₀ and σ_e = g s g⁻¹. (ii) In a regular hexagon the centre–edge-midpoint axis exits perpendicularly through the midpoint of the opposite edge. Its continuation is the symmetry axis of the next tile. The chain is a local geodesic of infinite length both ways, hence the full line. (iii) follows because open chain segments lie in open tiles, and relative interiors of distinct edges are disjoint.
- A2 — OK. Kite angles π/2, π/2, π/2, π/3 (sum 11π/6 < 2π, consistent). Right angles meet in pairs at mid e_i, so the sides lie straight along M_{e_i}. The union is simple: the outer sides lie in distinct tiles, and opposite tiles meet only at x, which is on no outer side. All angles are π/3 < π, so it is convex. By F2, K = K_x, and each kite holds only the one vertex x.
- A3 — OK. (≥): each edge segment meets only its own wall, and a separating wall must be crossed. (≤): y ∉ K_x, so y lies strictly across some M_{e_i}, and stepping across it lowers N by exactly 1. N = 0 forces x = y.
- A4 — OK. Immediate from A1(iii) and A3.
- A5 — OK. At right-angled corners opposite edges are collinear. The two perpendicular bisectors are perpendicular to ℓ at distinct points, so they are disjoint. The connectedness argument puts U and U′ on disjoint sides. This agrees with the Coxeter picture: K_x is a fundamental quadrilateral with angles π/3, and {s₁,s₃}, {s₂,s₄} generate infinite dihedral groups, so they are never joint descents.
- A6 — OK. Four distinct neighbours in two opposite pairs. At most one descent per pair (A5), and every neighbour differs by exactly ±1 (A4), so at least two neighbours are at +1.
- B1 — OK. The incidence counts 6F = L + 2E_int and 6F = Σ_∂ i + 4V_int, with Euler V − E + F = 1, give 3L − 2Σ_∂ i − 2V_int = 6. I re-derived this and checked it on one hexagon (6 = 6). The sector paragraph is correct: every non-boundary edge at x has both or neither tile in D, so D's tiles at x form exactly one of the two sectors cut out by the boundary edges, and i_D ∈ {1,2,3}.
- B2 — OK.
  - P ∩ B = {a, b}, both on ∂B, a ≠ b.
  - θ-curve step: int B is a face (it is open, closed in its face, and its frontier is Q₁ ∪ Q₂). The unbounded face is not int B, so the remaining bounded face Φ′ is the interior of the Jordan curve P ∪ Q. D = cl Φ′ is a union of tiles and is disjoint from int B.
  - At interior vertices of Q: exactly two faces have x in their frontier, and they take the two sectors, so i_D = 4 − i_B ≥ 2 by the hypothesis i_B ≤ 2.
  - Run argument: two consecutive i_D = 1 vertices share their tile, because the edge between them is a boundary edge of D. Three in a row put four consecutive P-edges on one hexagon, and the two-edge way round is shorter, so γ is not a geodesic.
  - Bound and arithmetic: the block bound k + ρ ≤ k + (ρ+4)/3 holds for ρ ≤ 2. Then 6 ≤ 2 + (p+3)/3 − (q−1) gives q ≤ p/3 − 2 < p, a contradiction with γ being a geodesic. I re-derived all of it.
- C1 — MINOR (see m1). The combinatorics are correct:
  - outer ends of radial edges lie in exactly two ring tiles, other outer vertices in one;
  - former boundary vertices get k + 1 + (2−k) + 1 = 4 hexagons in cyclic order;
  - the new boundary is a simple cycle;
  - the ring is an annulus glued to ∂X_r along its inner circle, so X_{r+1} is a disc.

  Only the Möbius exclusion is asserted rather than argued.
- C2 — OK. An edge tile gets the same tile from both ends: the unique tile across ι_r(uᵢu_{i+1}) from the image of the old hexagon. The cyclic assignment at ι_r(uᵢ) runs from the tile across ι_r(u_{i−1}uᵢ) to the tile across ι_r(uᵢu_{i+1}). The isometries are unique and agree on radial edges (same image segment, same inner end). Local isomorphism holds at former boundary vertices, at new vertices, and at interior edge points. I checked every case, k = 1 and k = 2.
- C3 — OK. This is the standard "locally convex immersed disc ⇒ isometric embedding" argument. By BH I.7.39, small balls are κ-cone balls on the link. For a link circle of length 2π the cone is an H² disc. For a link arc of length ≤ π (k ≤ 2, or a boundary edge point) the cone metric is the H² sector metric. So ι_r preserves d_X locally. X_r is compact and connected, hence geodesic (BH I.7.19). The image of an X-geodesic is a local geodesic of H², hence a geodesic (BH II.1.4(2)), which gives equality of distances.
- C4 — OK. Injectivity makes tile counts at a vertex transfer. Tiles meeting B_r and not in B_r are exactly the 4 − k tiles at boundary vertices, which are the images of the ring tiles. C3 applied to X_{r+1} (using C1 and C2 at level r+1) gives a bijection on tiles and a homeomorphism onto B_{r+1}. The induction order C1 → C2 → C3 → C4 is non-circular.
- D — OK. B2 applies by C4, so d_r = d_T on vertices of B_r. Since v is interior, all four T-edges at v lie in Γ_r. A6 then gives at least two neighbours at d_r + 1.
- Statement fidelity — OK. B_r, Γ_r, d_r, interior/boundary corner and neighbour are used exactly as in STATEMENT items 2 and 4–6. A boundary corner is never interior, so u ≠ v and the Theorem specialises to `NoInteriorMax r` for every r ≥ 0. The stronger claim (every vertex u ≠ v, at least two such neighbours) and recipe = geometric mosaic (C4) are what STATEMENT line 24 says is proved.

## Gaps

None.

## Minor issues (fixable in wording, no new mathematics)

- m1 (C1, step (ii)): "the coherent orientation of the hexagons around the cycle makes it an annulus" is asserted, not shown. A one-line fix: the ring's boundary contains the closed circle u₀…u_{n−1} and also the outer edges. A Möbius band has a single boundary circle, and a circle contains no proper subcircle. So the ring is not a Möbius band.
- m2 (B1): two facts are used without being named:
  - an edge point that lies in only one tile of D is on the manifold boundary ∂D (invariance of domain again);
  - the vertices lying on ∂D are exactly the L cycle vertices.
- m3 (C3): "convex since its angle is ≤ π, so its intrinsic metric is the restriction" mixes two facts. The relevant fact is that the κ-cone over a link arc of length α ≤ π, restricted to the ε-ball, is isometric to the H² sector of angle α. Convexity of that sector is what makes this the restricted H² metric. Same conclusion.
- m4 (C2): the direction of "cyclic order starting with the tile across ι_r(u_{i−1}uᵢ)" is implicit: it runs through the complementary sector away from the X_r-hexagons. Worth one clause.
- m5 (presentation): PROOF.md cites files outside the two-file packet (PRIOR-ART.md, REPORT.md, tools/, evidence/). None of them is needed for the mathematics. The cited standard facts (Coxeter flag-transitivity, Klein-model convexity, θ-curve lemma, BH I.7.19, I.7.39, II.1.4(2)) are standard and correctly applied.

## Referee's own check (evidence, not proof)

I built my own model, independent of the author's tools. G_T is the Cayley graph of W = ⟨s₀..s₃ | sᵢ², (sᵢs_{i+1})³⟩ (opposite generators free), using the integer Tits representation. Tiles are the cosets g⟨sᵢ,s_{i+1}⟩ and B_{r+1} = all tiles that share a vertex with B_r.

| r | tiles | vertices | interior | boundary |
|---|-------|----------|----------|----------|
| 0 | 1     | 6        | 0        | 6        |
| 1 | 13    | 48       | 6        | 42       |
| 2 | 85    | 294      | 48       | 246      |
| 3 | 505   | 1728     | 294      | 1434     |

Results:
- Every boundary vertex lies in ≤ 2 tiles.
- `NoInteriorMax` violations: 0.
- Strong-form violations (u ≠ v with fewer than 2 ascending neighbours): 0.
- d_r = d_{B_4} on all vertex pairs of B_r for r = 0, 1, 2: 0 mismatches.

The r = 1 count of 13 tiles also matches the recipe (1 + 6 vertex tiles + 6 edge tiles). Scripts were scratch files in <scratch-dir> and are not part of the review.
