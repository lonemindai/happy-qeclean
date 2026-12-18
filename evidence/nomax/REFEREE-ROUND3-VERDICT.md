VERDICT: NO GAP

Referee: independent cold read (Einstein subagent, 2026-11-27). Files read: STATEMENT.md, PROOF.md, SHA256SUMS only.

## Files judged (sha256sum, matches SHA256SUMS)
- 11b6e1a3928611d8b00740cbc431c02152479e71092b4a620b9e14be8f3ee77e  STATEMENT.md
- 5d4600e3fb5b61308a0b0f269057384986fe0f343fcb55326282c721868fc65d  PROOF.md

## Per-part verdicts
- A1 (mirrors): OK. The reflection in M_e is the conjugate of a generator of [6,4] (F1). The chain argument for M_e is sound: the perpendicular at an edge midpoint is unique, so the hexagon axes in successive tiles lie on one line, and segments of length 2·inradius cover it. The open chords lie in the open tiles, so M_e has no vertex on it. (iii) follows. Local finiteness gives the finiteness of walls meeting a compact set. (Minor m1.)
- A2 (cell of a vertex): OK. The kite angles are π/2, π/2, π/2 at x and the midpoints, and π/3 at the centre. Collinearity at the midpoints gives a quadrilateral with angles π/3 < π, hence convex. It is the intersection of the half-planes of its side lines that contain x (x is interior). A vertex in a kite is a vertex of that tile, so it is x.
- A3 (d_T = N): OK. (≥): each edge meets exactly its own wall and crosses it transversally, so it changes side for that wall alone. (≤): y ∉ K_x gives a wall M_{e_i} that separates x and y, and stepping across it lowers N by exactly 1.
- A4: OK.
- A5 (opposite edges): OK. Opposite edges lie on one line ℓ (right-angle corners). Their bisectors are perpendicular to ℓ at distinct points, so they are disjoint. The side argument gives U ∩ U′ = ∅, and A4 converts this into distances. "Opposite = not in a common tile" is correct at a degree-4 vertex.
- A6: OK. There are two opposite pairs; at most one of each pair descends, and the other neighbours ascend by exactly 1.
- B1 (Euler count): OK. I rechecked the algebra: 6F = L + 2E_int, E = L/2 + 3F, 6F = Σ i_D + 4V_int, and V − E + F = 1 give 3L − 2Σ i_D − 2V_int = 6. A single hexagon gives 6·1 = 6. The boundary edges are exactly the one-tile edges, by invariance of domain plus the fact that a D-tile point is never in another open tile. The sector paragraph is correct (membership changes only across the two boundary edges), so i_D ∈ {1,2,3}.
- B2 (convexity): OK.
  - P meets B exactly in {a, b}, both on ∂B, with a ≠ b.
  - θ-curve step: int B is open, connected and closed in its face, so it equals the face bounded by Q₁ ∪ Q₂. The unbounded face is a different one, so the bounded face is the one bounded by P ∪ Q for one Q. It is a union of open tiles plus skeleton (it is open and the skeleton is nowhere dense), so its closure D is a subcomplex. (Minor m2.)
  - Interior vertices of Q: the two sectors go to the two faces having x in their frontier, so i_D = 4 − i_B ≥ 2. This is the only place the "≤ 2 tiles" hypothesis is used, and correctly.
  - Run bound: three consecutive i_D = 1 vertices force 4 consecutive sides of one hexagon, which have a length-2 shortcut. The bound n − 2⌊n/3⌋ ≤ (n+4)/3 holds: checked n = 0..5 and in general, since ρ ≤ (ρ+4)/3 for ρ ≤ 2. The maximum is attained by (1,1,−1)-blocks.
  - Final arithmetic: 6 ≤ 3 + (p+3)/3 − q gives q ≤ p/3 − 2 < p, which contradicts geodesicity. The arithmetic is correct.
- C1 (recipe is a disc): OK, but compressed (minor m3). The cyclic chain of hexagons glued along radial edges is an annulus. The closing gluing is along two arcs that are disjoint in the linear chain, and orientations are coherent. The inner boundary circle is u₀ … u_{n−1}, with each u_i a boundary point of the ring whose link is the path E_{i−1}–V_i–E_i. A former boundary vertex gets k + 1 + (2 − k) + 1 = 4 hexagons in cyclic order. New boundary vertices get 1 or 2 hexagons, forming a sector with boundary extreme edges.
- C2 (development): OK.
  - An edge tile is assigned the same T-tile from both ends, because the boundary edge has a unique X_r-hexagon.
  - An isometry matching an oriented edge (or a vertex plus an oriented edge) is unique, because the stabiliser of an oriented edge in D6 is trivial.
  - On every radial edge the two isometries agree: both send it to the edge between consecutive tiles at ι(u_i), with the same inner end. I checked both the k = 1 and the k = 2 cases.
  - Local isomorphism holds at every vertex.
- C3 (local isometry ⇒ isometric embedding): OK.
  - BH I.7.39: small balls are cone balls on the link. The links are circles of length 2π (interior), or arcs of length π/2 or π (boundary).
  - A cone on an arc of length ≤ π is isometric to the H² sector with the restricted metric, since that sector is convex. This is exactly where k ≤ 2 is needed.
  - BH I.7.19 gives geodesics. The image of a geodesic is a local geodesic in H² (CAT(−1)), hence a geodesic (BH II.1.4(2)). The step is correct.
- C4 (recipe = mosaic): OK. Injectivity makes the tile counts at ι(x) equal the hexagon counts at x. The tiles of T outside B_r sharing a vertex with B_r are exactly the 4 − k tiles at the boundary images, i.e. the ring images. The induction closes, and the interior/boundary classification transfers. (Minor m4.)
- D: OK. B2 applies by C4, so d_r = d_T on B_r. A6 gives two ascending T-neighbours. v is interior, so all four T-edges at v are in Γ_r.
- Statement fidelity: OK.
  - A boundary corner (item 5) is a vertex of B_r and is not interior, so u ≠ v and the Theorem applies.
  - d_r is the graph distance in Γ_r (item 4), which is the d_B of B2.
  - Neighbours are Γ_r-neighbours (item 6).
  - "Strictly farther" follows from "= d + 1".
  - The recipe/geometric agreement claimed in STATEMENT line 24 is C4.
  - The case r = 0 is vacuous (no interior corners).

## Gaps
None found.

## Minor issues (wording/expansion, no new mathematics)
- m1 (A1(ii)/(iii)): Say explicitly that each open chord [mid e_k, mid e_{k+1}] lies in the open tile H_k (a chord of a convex polygon between points on non-adjacent sides). That is what gives "meets the skeleton only at the midpoints". Also say that the segments are collinear because the perpendicular to e_k at its midpoint is unique.
- m2 (B2, θ-curve): "D is a closed disc (Jordan–Schoenflies)" needs one more line. The bounded face Φ′ has frontier P ∪ Q, so it is closed in H² ∖ (P ∪ Q) and is a component of it. Being bounded, it is the interior of the Jordan curve P ∪ Q. Only then does Schoenflies apply to its closure.
- m3 (C1): The annulus argument is a sketch. Spell out three points: (i) a linear chain of discs glued along boundary arcs is a disc; (ii) the closing gluing (E_{n−1} to the first ring tile) is along two arcs that are disjoint in the linear chain, even when the first tile is a vertex tile; (iii) the inner boundary circle is u₀u₁…u_{n−1}, with u_i a boundary point of the ring whose link is the path E_{i−1}–(V_i)–E_i. STATEMENT item 3 also leaves implicit that an edge tile's radial edges are its sides adjacent to the glued edge, and a vertex tile's are its two sides at u_i. Say so.
- m4 (C4): State the induction hypothesis as "ι_r maps the hexagons of X_r bijectively onto the tiles of B_r" (not just ι_r(X_r) = B_r as sets). The proof uses this tile-level form, which follows from the set form, but it should be explicit.
- m5 (C3): The local-isomorphism property is stated at vertices but used at interior edge points. Add the one-line derivation (the PROOF gives it in a parenthesis; make it part of C2's conclusion).
- m6: The Part A cross-check (b) cites Davis theorem/lemma numbers that I did not verify. They are explicitly marked "not used in the proof" and do not affect the verdict. Likewise the references to PRIOR-ART.md, REPORT.md and the instruments are outside the proof and were not read.

## Referee's own checks (evidence, not proof)
I wrote my own throwaway builder of the recipe complex X_r (STATEMENT item 3) in a scratch directory, independent of the author's tools, and checked r = 0..3:
- F = 1, 13, 85, 505
- χ = 1 at every r
- boundary vertices distinct, each in k ∈ {1,2} hexagons, with k matching the recipe's counts
- for every vertex u and every interior v ≠ u, at least two neighbours w with d_r(u,w) = d_r(u,v) + 1 (holds)
- zero peaks for boundary u
- d_r = d_{r+1} on the vertices of X_r for r = 0, 1, 2, the convexity that B2 predicts (holds)

The r = 4 run was stopped for time.
