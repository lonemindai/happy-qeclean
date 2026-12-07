/-
  HappyQEC/Tiling/NoMax.lean — the curvature lemma NoInteriorMax.

  **The statement `NoInteriorMax r`, for every radius `r`.** The skeleton of the corner-level
  mosaic `vpatch r` (HappyQEC/Tiling/Corner.lean, tied to S0's leg-level `patch r` by
  `vpatch_tied`) as a Mathlib `SimpleGraph ℕ`; graph distance = `SimpleGraph.dist` (walks inside
  the mosaic only). A corner is *interior* when it lies in four tiles of the mosaic (in the
  {6,4} tiling every corner lies in exactly four tiles, so this is "all its tiles are in the
  mosaic"), and a *boundary corner* when it lies in one, two or three.

  `NoInteriorMax r`: for every boundary corner `u` and every interior corner `v`, some neighbour
  `w` of `v` has `dist u w > dist u v` (PYHP arXiv:1503.06237, AdSCFT24.tex:369; stage S3 of the plan
  in the paper's Limitations section).

  Proved here: the generic reduction `noInteriorMax_of_lemmas` (every `r`): `NoInteriorMax r`
  follows from three lemmas about the skeleton, named `SkelBipartite r`, `HasOpposite r` and
  `OppNotBothCloser r`. These three are what PROOF.md's Parts A–C prove on paper for every `r`;
  they are not proved here for every `r`. The kernel-checked distance certificate
  `dist_eq_of_certOK` is used by NoMaxSmall1.lean and NoMaxLemmas1.lean for radius 1.
-/
import HappyQEC.Tiling.Corner
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

namespace HappyQEC.Tiling

/-- The six legs of a tile as ordered corner pairs (leg `l` from corner `l` to corner `l+1`). -/
def tileEdges (T : List ℕ) : List (ℕ × ℕ) :=
  (List.range 6).map fun l => (T.getD l 0, T.getD ((l + 1) % 6) 0)

/-- All legs of the mosaic as corner pairs. -/
def VPatch.edges (V : VPatch) : List (ℕ × ℕ) := V.tiles.flatMap tileEdges

/-- The skeleton: corners joined by the legs (edges) of the tiles. -/
def VPatch.skel (V : VPatch) : SimpleGraph ℕ := SimpleGraph.fromRel fun x y => (x, y) ∈ V.edges

/-- Number of tiles of the mosaic containing corner `x`. -/
def VPatch.tilesAt (V : VPatch) (x : ℕ) : ℕ := V.tiles.countP fun T => T.contains x

/-- Interior corner: in four tiles of the mosaic. -/
def VPatch.IsInterior (V : VPatch) (x : ℕ) : Prop := V.tilesAt x = 4

/-- Boundary corner: a corner of the mosaic in fewer than four of its tiles. -/
def VPatch.IsBoundary (V : VPatch) (x : ℕ) : Prop := 0 < V.tilesAt x ∧ V.tilesAt x < 4

/-- No interior distance peak, for one mosaic. -/
def VPatch.NoInteriorMax (V : VPatch) : Prop :=
  ∀ u v, V.IsBoundary u → V.IsInterior v →
    ∃ w, V.skel.Adj v w ∧ V.skel.dist u v < V.skel.dist u w

/-- **`NoInteriorMax r`** (PLAN.md S3): in the radius-`r` mosaic, for every boundary corner `u`
    and every interior corner `v`, some neighbour of `v` is strictly farther from `u` than `v`. -/
def NoInteriorMax (r : ℕ) : Prop := (vpatch r).NoInteriorMax

/-- The target for every radius. -/
def NoInteriorMaxAll : Prop := ∀ r, NoInteriorMax r

/-! ## The three lemmas the paper proof supplies, and the reduction -/

/-- `w` and `w'` are opposite neighbours of `v`: both adjacent to `v`, distinct, and no tile
    contains all three (in {6,4}: the two edges continue each other straight through `v`). -/
def VPatch.Opposite (V : VPatch) (v w w' : ℕ) : Prop :=
  V.skel.Adj v w ∧ V.skel.Adj v w' ∧ w ≠ w' ∧ ∀ T ∈ V.tiles, ¬ (v ∈ T ∧ w ∈ T ∧ w' ∈ T)

/-- Neighbours are never at equal distance from a boundary corner (PROOF.md A4 with B2). -/
def SkelBipartite (r : ℕ) : Prop :=
  ∀ u x y, (vpatch r).IsBoundary u → (vpatch r).skel.Adj x y →
    (vpatch r).skel.dist u x ≠ (vpatch r).skel.dist u y

/-- Every interior corner has a pair of opposite neighbours (PROOF.md C1). -/
def HasOpposite (r : ℕ) : Prop :=
  ∀ v, (vpatch r).IsInterior v → ∃ w w', (vpatch r).Opposite v w w'

/-- Opposite neighbours are never both closer to a boundary corner (PROOF.md A5 with B2, C4). -/
def OppNotBothCloser (r : ℕ) : Prop :=
  ∀ u v w w', (vpatch r).IsBoundary u → (vpatch r).IsInterior v → (vpatch r).Opposite v w w' →
    ¬ ((vpatch r).skel.dist u w < (vpatch r).skel.dist u v ∧
       (vpatch r).skel.dist u w' < (vpatch r).skel.dist u v)

/-- **Reduction (every `r`).** The three lemmas give `NoInteriorMax r`. -/
theorem noInteriorMax_of_lemmas (r : ℕ) (hb : SkelBipartite r) (ho : HasOpposite r)
    (hc : OppNotBothCloser r) : NoInteriorMax r := by
  intro u v hu hv
  obtain ⟨w, w', hop⟩ := ho v hv
  have hnot := hc u v w w' hu hv hop
  obtain ⟨hw, hw', _, _⟩ := hop
  by_cases h1 : (vpatch r).skel.dist u w < (vpatch r).skel.dist u v
  · refine ⟨w', hw', ?_⟩
    have h2 : ¬ (vpatch r).skel.dist u w' < (vpatch r).skel.dist u v := fun h => hnot ⟨h1, h⟩
    have h3 := hb u v w' hu hw'
    omega
  · refine ⟨w, hw, ?_⟩
    have h3 := hb u v w hu hw
    omega

/-! ## Distance certificates (for kernel checks at small radii) -/

/-- A distance certificate from `u` on the graph with edge list `E` over corners `< n`:
    `f[x]` is the claimed distance; `f[u] = 0`; along every edge `f` changes by at most one;
    every `x ≠ u` has a neighbour `y` with `f[y] + 1 = f[x]`. -/
def certOK (n : ℕ) (E : List (ℕ × ℕ)) (u : ℕ) (f : List ℕ) : Bool :=
  (f.length == n) && decide (u < n) && (f.getD u 1 == 0) &&
  E.all (fun e => decide (e.1 < n) && decide (e.2 < n) &&
    decide (f.getD e.2 0 ≤ f.getD e.1 0 + 1) && decide (f.getD e.1 0 ≤ f.getD e.2 0 + 1)) &&
  (List.range n).all (fun x => (x == u) || E.any (fun e =>
    (e.1 == x && e.2 != x && f.getD e.2 0 + 1 == f.getD x 0) ||
    (e.2 == x && e.1 != x && f.getD e.1 0 + 1 == f.getD x 0)))

section cert
variable {E : List (ℕ × ℕ)}

/-- The graph of an edge list. -/
abbrev graphOf (E : List (ℕ × ℕ)) : SimpleGraph ℕ := SimpleGraph.fromRel fun x y => (x, y) ∈ E

lemma adj_graphOf {x y : ℕ} : (graphOf E).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E) := by
  simp [graphOf, SimpleGraph.fromRel_adj]

theorem dist_eq_of_certOK {n u : ℕ} {f : List ℕ} (h : certOK n E u f = true) :
    ∀ x < n, (graphOf E).dist u x = f.getD x 0 := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hlen, hu⟩, hfu⟩, hE⟩, hP⟩ := h
  have hfu0 : f.getD u 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; rw [List.getD_eq_getElem _ _ (by omega)] at hfu; exact hfu
  -- f changes by at most one along every edge of the graph
  have hstep : ∀ a b, (graphOf E).Adj a b → f.getD b 0 ≤ f.getD a 0 + 1 := by
    intro a b hab
    rcases (adj_graphOf.mp hab).2 with hm | hm
    · exact (hE _ hm).1.2
    · exact (hE _ hm).2
  -- lower bound: along any walk
  have hwalk : ∀ a c (p : (graphOf E).Walk a c), f.getD c 0 ≤ f.getD a 0 + p.length := by
    intro a c p
    induction p with
    | nil => simp
    | cons hab p ih => have := hstep _ _ hab; simp only [SimpleGraph.Walk.length_cons]; omega
  -- upper bound: a walk of length f[x] from u, for every x < n
  have hup : ∀ k, ∀ x < n, f.getD x 0 = k → ∃ p : (graphOf E).Walk u x, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro x hx hk
      by_cases hxu : x = u
      · subst hxu; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · rcases hP x hx with h | ⟨e, he, h⟩
        · exact absurd h hxu
        · rcases h with ⟨⟨_, _⟩, h⟩ | ⟨⟨_, _⟩, h⟩ <;> omega
    | succ k ih =>
      intro x hx hk
      by_cases hxu : x = u
      · subst hxu; omega
      · rcases hP x hx with h | ⟨e, he, h⟩
        · exact absurd h hxu
        · rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
          · obtain ⟨p, hp⟩ := ih e.2 (hE e he).1.1.2 (by omega)
            have hadj : (graphOf E).Adj e.2 x := by
              rw [adj_graphOf]; refine ⟨h2, Or.inr ?_⟩
              rw [← h1]; exact he
            exact ⟨p.concat hadj, by simp [hp]⟩
          · obtain ⟨p, hp⟩ := ih e.1 (hE e he).1.1.1 (by omega)
            have hadj : (graphOf E).Adj e.1 x := by
              rw [adj_graphOf]; refine ⟨h2, Or.inl ?_⟩
              rw [← h1]; exact he
            exact ⟨p.concat hadj, by simp [hp]⟩
  intro x hx
  obtain ⟨p, hp⟩ := hup _ x hx rfl
  have hr : (graphOf E).Reachable u x := ⟨p⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have h1 := SimpleGraph.dist_le p
  have h2 := hwalk u x q
  omega

end cert

lemma VPatch.skel_eq (V : VPatch) : V.skel = graphOf V.edges := rfl

/-! ## A checker for `NoInteriorMax` at one radius, and its soundness -/

/-- For every boundary corner `u` there is a certificate `f` (looked up in `certs`) that is a
    valid distance certificate, and every interior corner `v` has a neighbour `w` with
    `f[w] = f[v] + 1`. -/
def nomaxOK (V : VPatch) (certs : List (ℕ × List ℕ)) : Bool :=
  (List.range V.nv).all fun u => !(decide (0 < V.tilesAt u) && decide (V.tilesAt u < 4)) ||
    match certs.lookup u with
    | none => false
    | some f => certOK V.nv V.edges u f && (List.range V.nv).all fun v => !(V.tilesAt v == 4) ||
        V.edges.any fun e => (e.1 == v && f.getD e.2 0 == f.getD v 0 + 1) ||
          (e.2 == v && f.getD e.1 0 == f.getD v 0 + 1)

theorem nomaxOK_sound (V : VPatch) (certs : List (ℕ × List ℕ)) (h : nomaxOK V certs = true)
    (hnv : ∀ x, V.nv ≤ x → V.tilesAt x = 0) : V.NoInteriorMax := by
  intro u v hu hv
  have hun : u < V.nv := by
    by_contra hc; have := hnv u (by omega); unfold VPatch.IsBoundary at hu; omega
  have hvn : v < V.nv := by
    by_contra hc; have := hnv v (by omega); unfold VPatch.IsInterior at hv; omega
  unfold nomaxOK at h
  rw [List.all_eq_true] at h
  have hu' := h u (List.mem_range.mpr hun)
  unfold VPatch.IsBoundary at hu
  simp only [hu.1, hu.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hu'
  cases hf : certs.lookup u with
  | none => rw [hf] at hu'; exact absurd hu' (by simp)
  | some f =>
    rw [hf] at hu'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hu'
    obtain ⟨hc, hall⟩ := hu'
    have hd := dist_eq_of_certOK hc
    have hv' := hall v hvn
    unfold VPatch.IsInterior at hv
    simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv'
    obtain ⟨e, he, hcase⟩ := hv'
    -- endpoints of certificate edges are corners
    have hE := hc
    simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hE
    obtain ⟨⟨_, hEb⟩, _⟩ := hE
    have hb := hEb e he
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e.2, ?_, ?_⟩
      · rw [VPatch.skel_eq, adj_graphOf]
        refine ⟨fun h => ?_, Or.inl (by rw [← h1]; exact he)⟩
        rw [← h] at h2; omega
      · rw [VPatch.skel_eq, hd v hvn, hd e.2 hb.1.1.2, h2]; omega
    · refine ⟨e.1, ?_, ?_⟩
      · rw [VPatch.skel_eq, adj_graphOf]
        refine ⟨fun h => ?_, Or.inr (by rw [← h1]; exact he)⟩
        rw [← h] at h2; omega
      · rw [VPatch.skel_eq, hd v hvn, hd e.1 hb.1.1.1, h2]; omega

/-- Corners outside `0 … nv-1` are in no tile, for a tied mosaic. -/
lemma tilesAt_eq_zero_of_tied {P : Patch} {V : VPatch} (hT : Tied P V) (x : ℕ) (hx : V.nv ≤ x) :
    V.tilesAt x = 0 := by
  unfold VPatch.tilesAt
  rw [List.countP_eq_zero]
  intro T hTm
  have := (hT.shape T hTm).2.2
  simp only [List.contains_iff_mem, decide_eq_true_eq]
  intro hmem; have := this x hmem; omega

end HappyQEC.Tiling
