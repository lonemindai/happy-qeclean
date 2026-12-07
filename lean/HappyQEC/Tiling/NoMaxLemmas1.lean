/-
  HappyQEC/Tiling/NoMaxLemmas1.lean — the curvature lemma NoInteriorMax.

  **The three lemmas of the reduction, kernel-checked at radius 1.** `SkelBipartite 1`,
  `HasOpposite 1` and `OppNotBothCloser 1` are proved from the r = 1 distance certificates of
  NoMaxSmall1.lean through Bool checkers with soundness theorems; then `NoInteriorMax 1` is
  re-derived through `noInteriorMax_of_lemmas`. This shows the reduction's hypotheses are true
  where they can be checked. For r ≥ 2 they are the missing lemmas (HANDOFF-FABLE.md §5).
-/
import HappyQEC.Tiling.NoMaxSmall1

set_option autoImplicit false
set_option maxRecDepth 100000

namespace HappyQEC.Tiling

/-- Neighbours of `v` read off the edge list. -/
def nbrsOf (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (E.filter fun e => e.1 == v).map (·.2) ++ (E.filter fun e => e.2 == v).map (·.1)

lemma mem_nbrsOf_of_adj {E : List (ℕ × ℕ)} {v w : ℕ} (h : (graphOf E).Adj v w) : w ∈ nbrsOf E v := by
  rw [adj_graphOf] at h
  obtain ⟨_, h | h⟩ := h
  · simp only [nbrsOf, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact Or.inl ⟨(v, w), ⟨h, rfl⟩, rfl⟩
  · simp only [nbrsOf, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact Or.inr ⟨(w, v), ⟨h, rfl⟩, rfl⟩

lemma adj_of_mem_nbrsOf {E : List (ℕ × ℕ)} {v w : ℕ} (h : w ∈ nbrsOf E v) (hne : v ≠ w) :
    (graphOf E).Adj v w := by
  rw [adj_graphOf]
  simp only [nbrsOf, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h
  rcases h with ⟨e, ⟨he, h1⟩, rfl⟩ | ⟨e, ⟨he, h1⟩, rfl⟩
  · exact ⟨hne, Or.inl (by rw [← h1]; exact he)⟩
  · exact ⟨hne, Or.inr (by rw [← h1]; exact he)⟩

/-- Bool form of "no tile contains `v`, `w` and `w'`". -/
def noCommonTile (V : VPatch) (v w w' : ℕ) : Bool :=
  V.tiles.all fun T => !(T.contains v && T.contains w && T.contains w')

lemma noCommonTile_iff (V : VPatch) (v w w' : ℕ) :
    noCommonTile V v w w' = true ↔ ∀ T ∈ V.tiles, ¬ (v ∈ T ∧ w ∈ T ∧ w' ∈ T) := by
  simp only [noCommonTile, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
    ne_eq, Bool.and_eq_true, List.contains_iff_mem, and_assoc]

/-- Checker for the three lemmas at one radius, from distance certificates. -/
def lemmasOK (V : VPatch) (certs : List (ℕ × List ℕ)) : Bool :=
  -- every interior corner has an opposite pair
  ((List.range V.nv).all fun v => !(V.tilesAt v == 4) ||
    (nbrsOf V.edges v).any fun w => (nbrsOf V.edges v).any fun w' =>
      (w != v) && (w' != v) && (w != w') && noCommonTile V v w w') &&
  -- per boundary corner: a valid certificate, neighbours never equidistant, and opposite
  -- neighbours of an interior corner never both closer
  ((List.range V.nv).all fun u => !(decide (0 < V.tilesAt u) && decide (V.tilesAt u < 4)) ||
    match certs.lookup u with
    | none => false
    | some f => certOK V.nv V.edges u f &&
        (V.edges.all fun e => f.getD e.1 0 != f.getD e.2 0) &&
        ((List.range V.nv).all fun v => !(V.tilesAt v == 4) ||
          (nbrsOf V.edges v).all fun w => (nbrsOf V.edges v).all fun w' =>
            (w == w') || !(noCommonTile V v w w') || !(decide (f.getD w 0 < f.getD v 0)) ||
              !(decide (f.getD w' 0 < f.getD v 0))))

lemma cert_endpoints (r : ℕ) {u : ℕ} {f : List ℕ} (hc : certOK (vpatch r).nv (vpatch r).edges u f = true)
    {e : ℕ × ℕ} (he : e ∈ (vpatch r).edges) : e.1 < (vpatch r).nv ∧ e.2 < (vpatch r).nv := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact (hc.1.2 e he).1.1

section
variable (r : ℕ) (certs : List (ℕ × List ℕ)) (h : lemmasOK (vpatch r) certs = true)
include h

/-- Corners of a certificate edge are below `nv`; certificate distances are graph distances. -/
lemma cert_facts (u : ℕ) (hu : (vpatch r).IsBoundary u) :
    ∃ f, certOK (vpatch r).nv (vpatch r).edges u f = true ∧
      (∀ e ∈ (vpatch r).edges, f.getD e.1 0 ≠ f.getD e.2 0) ∧
      (∀ v, v < (vpatch r).nv → (vpatch r).tilesAt v = 4 → ∀ w ∈ nbrsOf (vpatch r).edges v,
        ∀ w' ∈ nbrsOf (vpatch r).edges v, w ≠ w' → noCommonTile (vpatch r) v w w' = true →
          ¬ (f.getD w 0 < f.getD v 0 ∧ f.getD w' 0 < f.getD v 0)) := by
  have hun : u < (vpatch r).nv := by
    by_contra hc
    have := tilesAt_eq_zero_of_tied (vpatch_tied r) u (by omega)
    unfold VPatch.IsBoundary at hu; omega
  unfold lemmasOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hu' := h.2 u hun
  unfold VPatch.IsBoundary at hu
  simp only [hu.1, hu.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hu'
  cases hf : certs.lookup u with
  | none => rw [hf] at hu'; exact absurd hu' (by simp)
  | some f =>
    rw [hf] at hu'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hu'
    obtain ⟨⟨hc, hb⟩, ho⟩ := hu'
    refine ⟨f, hc, hb, fun v hv hv4 w hw w' hw' hne hnc => ?_⟩
    have := ho v hv
    simp only [hv4, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp,
      decide_eq_true_eq] at this
    have h2 := this w hw w' hw'
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at h2
    rintro ⟨a, b⟩
    rcases h2 with ((h2 | h2) | h2) | h2
    · exact hne h2
    · rw [hnc] at h2; exact absurd h2 (by decide)
    · exact h2 a
    · exact h2 b

theorem skelBipartite_of_lemmasOK : SkelBipartite r := by
  intro u x y hu hxy
  obtain ⟨f, hc, hb, _⟩ := cert_facts r certs h u hu
  have hd := dist_eq_of_certOK hc
  have hxy' := hxy
  rw [VPatch.skel_eq, adj_graphOf] at hxy'
  obtain ⟨_, hm | hm⟩ := hxy'
  · obtain ⟨h1, h2⟩ := cert_endpoints r hc hm
    rw [VPatch.skel_eq, hd x h1, hd y h2]; exact hb _ hm
  · obtain ⟨h1, h2⟩ := cert_endpoints r hc hm
    rw [VPatch.skel_eq, hd x h2, hd y h1]; exact (hb _ hm).symm

theorem hasOpposite_of_lemmasOK : HasOpposite r := by
  intro v hv
  have hvn : v < (vpatch r).nv := by
    by_contra hc
    have := tilesAt_eq_zero_of_tied (vpatch_tied r) v (by omega)
    unfold VPatch.IsInterior at hv; omega
  unfold lemmasOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1 v hvn
  unfold VPatch.IsInterior at hv
  simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  obtain ⟨w, hw, w', hw', ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := this
  refine ⟨w, w', ?_, ?_, h3, (noCommonTile_iff _ _ _ _).mp h4⟩
  · rw [VPatch.skel_eq]; exact adj_of_mem_nbrsOf hw (Ne.symm h1)
  · rw [VPatch.skel_eq]; exact adj_of_mem_nbrsOf hw' (Ne.symm h2)

theorem oppNotBothCloser_of_lemmasOK : OppNotBothCloser r := by
  intro u v w w' hu hv hop
  obtain ⟨f, hc, _, ho⟩ := cert_facts r certs h u hu
  have hd := dist_eq_of_certOK hc
  have hvn : v < (vpatch r).nv := by
    by_contra hcn
    have := tilesAt_eq_zero_of_tied (vpatch_tied r) v (by omega)
    unfold VPatch.IsInterior at hv; omega
  obtain ⟨hw, hw', hne, hnt⟩ := hop
  have hwm := mem_nbrsOf_of_adj (by rw [← VPatch.skel_eq]; exact hw)
  have hwm' := mem_nbrsOf_of_adj (by rw [← VPatch.skel_eq]; exact hw')
  -- the neighbours are corners
  have hwn : w < (vpatch r).nv := by
    rw [VPatch.skel_eq, adj_graphOf] at hw
    obtain ⟨_, hm | hm⟩ := hw
    · exact (cert_endpoints r hc hm).2
    · exact (cert_endpoints r hc hm).1
  have hwn' : w' < (vpatch r).nv := by
    rw [VPatch.skel_eq, adj_graphOf] at hw'
    obtain ⟨_, hm | hm⟩ := hw'
    · exact (cert_endpoints r hc hm).2
    · exact (cert_endpoints r hc hm).1
  rw [VPatch.skel_eq, hd v hvn, hd w hwn, hd w' hwn']
  exact ho v hvn hv w hwm w' hwm' hne ((noCommonTile_iff _ _ _ _).mpr hnt)

end

theorem lemmasOK_1 : lemmasOK (vpatch 1) certs1 = true := by decide +kernel

theorem skelBipartite_1 : SkelBipartite 1 := skelBipartite_of_lemmasOK 1 certs1 lemmasOK_1
theorem hasOpposite_1 : HasOpposite 1 := hasOpposite_of_lemmasOK 1 certs1 lemmasOK_1
theorem oppNotBothCloser_1 : OppNotBothCloser 1 := oppNotBothCloser_of_lemmasOK 1 certs1 lemmasOK_1

/-- `NoInteriorMax 1` again, this time through the reduction. -/
theorem noInteriorMax_1_via_lemmas : NoInteriorMax 1 :=
  noInteriorMax_of_lemmas 1 skelBipartite_1 hasOpposite_1 oppNotBothCloser_1

end HappyQEC.Tiling
