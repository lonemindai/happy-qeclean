/-
  HappyQEC/Tiling/Order.lean — every-radius tiling.

  **Structural lemma 6 (isometry order, every radius).** In the radius-`r` patch, every tile
  `t` is glued to at most 3 tiles with a smaller id (counted with multiplicity, one per glued
  edge).  This is the ordering behind HaPPY's Theorem 1 argument (each six-leg perfect tensor
  with ≤ 3 legs to earlier tensors is proportional to an isometry from those legs), which stage
  S1 will use to prove that the contracted state is nonzero for every `r`.

  Per layer: an edge tile has one inward edge (to an old tile), and each ring tile has one
  radial edge to the previous ring tile (except the first) plus, for the last ring tile only,
  one radial edge to the first.  So ≤ 1 + 2.
-/
import HappyQEC.Tiling.Patch
import HappyQEC.Tiling.Partition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace HappyQEC.Tiling

/-- Glued edge `q` joins tile `t` to a tile with a smaller id. -/
def earlier (t : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (q.1 == t && decide (q.2.2.1 < t)) || (q.2.2.1 == t && decide (q.1 < t))

/-- Number of glued edges joining `t` to smaller ids. -/
def earlierCount (P : Patch) (t : ℕ) : ℕ := P.internal.countP (earlier t)

/-- Invariant: every boundary leg and every glued edge is on existing tiles. -/
def TilesOK (P : Patch) : Prop :=
  (∀ b ∈ P.bnd, b.1 < P.nT) ∧ ∀ q ∈ P.internal, q.1 < P.nT ∧ q.2.2.1 < P.nT

lemma mem_outerOf {i : ℕ} {xs : List RT} {b : BLeg} (h : b ∈ outerOf i xs) :
    i ≤ b.1 ∧ b.1 < i + xs.length := by
  induction xs generalizing i with
  | nil => simp [outerOf] at h
  | cons x xs ih =>
    simp only [outerOf, List.mem_append] at h
    rcases h with h | h
    · cases x <;> simp only [outer, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl | rfl | rfl <;> simp
    · have := ih h; simp only [List.length_cons]; omega

lemma mem_inwardOf {i : ℕ} {xs : List RT} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ inwardOf i xs) :
    i ≤ q.2.2.1 ∧ q.2.2.1 < i + xs.length ∧ (q.1, q.2.1) ∈ inFst xs := by
  induction xs generalizing i with
  | nil => simp [inwardOf] at h
  | cons x xs ih =>
    cases x with
    | V =>
      simp only [inwardOf] at h
      have := ih h; simp only [List.length_cons, inFst]; exact ⟨by omega, by omega, this.2.2⟩
    | E t l =>
      simp only [inwardOf, List.mem_cons] at h
      rcases h with rfl | h
      · simp [inFst]
      · have := ih h; simp only [List.length_cons, inFst, List.mem_cons]
        exact ⟨by omega, by omega, Or.inr this.2.2⟩

lemma inFst_ringOf_mem {bs : List BLeg} {p : ℕ × ℕ} (h : p ∈ inFst (ringOf bs)) :
    ∃ b ∈ bs, b.1 = p.1 := by
  rw [inFst_ringOf, List.mem_map] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl⟩

lemma mem_radialOf {n : ℕ} {xs : List RT} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ radialOf n xs) :
    n ≤ q.1 ∧ q.1 < n + xs.length ∧ n ≤ q.2.2.1 ∧ q.2.2.1 < n + xs.length := by
  simp only [radialOf, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  have := Nat.mod_lt (j + 1) (show 0 < xs.length by omega)
  simp only; omega

theorem tilesOK_step (P : Patch) (h : TilesOK P) : TilesOK (step P) := by
  obtain ⟨hb, hi⟩ := h
  refine ⟨fun b hb' => ?_, fun q hq => ?_⟩
  · have := mem_outerOf hb'; simp only [step]; omega
  · simp only [step, List.mem_append] at hq ⊢
    rcases hq with (hq | hq) | hq
    · have := hi q hq; omega
    · obtain ⟨h1, h2, h3⟩ := mem_inwardOf hq
      obtain ⟨b, hbm, hbe⟩ := inFst_ringOf_mem h3
      have := hb b hbm; simp only at hbe; omega
    · have := mem_radialOf hq; omega

theorem tilesOK_patch (r : ℕ) : TilesOK (patch r) := by
  induction r with
  | zero => refine ⟨?_, ?_⟩ <;> decide
  | succ r ih => exact tilesOK_step _ ih

/-- At most one inward edge ends at a given tile. -/
lemma countP_inward_le (i t : ℕ) (xs : List RT) :
    (inwardOf i xs).countP (fun q => q.2.2.1 == t) ≤ 1 := by
  induction xs generalizing i with
  | nil => simp [inwardOf]
  | cons x xs ih =>
    cases x with
    | V => simpa [inwardOf] using ih (i + 1)
    | E a l =>
      simp only [inwardOf, List.countP_cons]
      by_cases ht : i = t
      · subst ht
        have h0 : (inwardOf (i + 1) xs).countP (fun q => q.2.2.1 == i) = 0 := by
          rw [List.countP_eq_zero]
          intro q hq
          have := (mem_inwardOf hq).1
          simp; omega
        simp [h0]
      · have := ih (i + 1); simp [ht]; omega

/-- At most two indices `j < m` satisfy `j = a ∨ (j + 1) % m = a`. -/
lemma countP_range_two (m a : ℕ) :
    (List.range m).countP (fun j => decide (j = a ∨ (j + 1) % m = a)) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have hsub : ((Finset.range m).filter fun j => j = a ∨ (j + 1) % m = a) ⊆ {a, (a + m - 1) % m} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjm, h | h⟩ := hj
    · simp [h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      by_cases hl : j + 1 < m
      · rw [Nat.mod_eq_of_lt hl] at h
        rw [← h, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjm]
      · have hjm' : j + 1 = m := by omega
        rw [hjm', Nat.mod_self] at h
        subst h
        rw [show 0 + m - 1 = j by omega, Nat.mod_eq_of_lt hjm]
  have hc := Finset.card_le_card hsub
  have h2 : ({a, (a + m - 1) % m} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hl : ((List.range m).filter fun j => decide (j = a ∨ (j + 1) % m = a)).length =
      ((Finset.range m).filter fun j => j = a ∨ (j + 1) % m = a).card := by
    rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
      Multiset.coe_card]
  omega

/-- **Structural lemma 6.** Every tile of every radius is glued to at most 3 earlier tiles. -/
theorem earlierCount_le_three (r : ℕ) : ∀ t < (patch r).nT, earlierCount (patch r) t ≤ 3 := by
  induction r with
  | zero => intro t ht; simp [patch, centre, earlierCount]
  | succ r ih =>
    intro t ht
    have hok := tilesOK_patch r
    set P := patch r with hP
    show (step P).internal.countP (earlier t) ≤ 3
    simp only [step, List.countP_append]
    by_cases hold : t < P.nT
    · -- old tile: the new edges all lie on new tiles at their second end (and radial at both)
      have h1 : (inwardOf P.nT (ringOf P.bnd)).countP (earlier t) = 0 := by
        rw [List.countP_eq_zero]; intro q hq
        have := (mem_inwardOf hq).1
        simp only [earlier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          not_or, not_and]
        exact ⟨fun _ => by omega, fun h => by omega⟩
      have h2 : (radialOf P.nT (ringOf P.bnd)).countP (earlier t) = 0 := by
        rw [List.countP_eq_zero]; intro q hq
        have := mem_radialOf hq
        simp only [earlier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          not_or, not_and]
        exact ⟨fun h => by omega, fun h => by omega⟩
      have := ih t hold
      simp only [earlierCount] at this
      omega
    · -- new tile: no old edge touches it; ≤ 1 inward, ≤ 2 radial
      have h0 : P.internal.countP (earlier t) = 0 := by
        rw [List.countP_eq_zero]; intro q hq
        have := hok.2 q hq
        simp only [earlier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          not_or, not_and]
        exact ⟨fun h => by omega, fun h => by omega⟩
      have h1 : (inwardOf P.nT (ringOf P.bnd)).countP (earlier t) ≤ 1 := by
        refine le_trans (List.countP_mono_left ?_) (countP_inward_le P.nT t _)
        intro q hq he
        obtain ⟨-, -, h3⟩ := mem_inwardOf hq
        obtain ⟨b, hbm, hbe⟩ := inFst_ringOf_mem h3
        have := hok.1 b hbm
        simp only [earlier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        simp only at hbe
        simp only [beq_iff_eq]
        rcases he with ⟨h, -⟩ | ⟨h, -⟩
        · omega
        · exact h
      have h2 : (radialOf P.nT (ringOf P.bnd)).countP (earlier t) ≤ 2 := by
        simp only [radialOf, List.countP_map]
        refine le_trans (List.countP_mono_left ?_) (countP_range_two (ringOf P.bnd).length (t - P.nT))
        intro j _ he
        simp only [Function.comp, earlier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at he
        simp only [decide_eq_true_eq]
        rcases he with ⟨h, -⟩ | ⟨h, -⟩
        · left; omega
        · right; omega
      omega

end HappyQEC.Tiling
