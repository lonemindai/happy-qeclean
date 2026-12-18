/-
  HappyQEC/Tiling/T1/Basic.lean — the Lean patch is the {6,4} tiling.

  Leg-level facts about the frozen recipe `patch r` (HappyQEC/Tiling/Patch.lean, unedited):
  * `Glued P x y`: leg `x = (tile, leg)` is glued to leg `y`; partners are unique (from the frozen
    `legsPartition_all`), boundary legs have none, every leg of `patch r` is glued in `patch (r+1)`;
  * `Step P x y`: one turn of the walk around a vertex: cross the edge at `x`, then take the next leg
    counter-clockwise on the tile reached; `Fan4 P x`: the walk at `x` closes after four turns;
  * ring index lemmas for one layer `step P` (copied from HappyQEC/S4/Ring.lean so that this file
    imports only the light Tiling modules, plus new exact versions).
-/
import HappyQEC.Tiling.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace HappyQEC.Tiling.T1
open HappyQEC.Tiling

/-! ## Glued legs -/

/-- Leg `x` of `P` is glued to leg `y`. -/
def Glued (P : Patch) (x y : ℕ × ℕ) : Prop :=
  (x.1, x.2, y.1, y.2) ∈ P.internal ∨ (y.1, y.2, x.1, x.2) ∈ P.internal

theorem Glued.symm {P : Patch} {x y : ℕ × ℕ} (h : Glued P x y) : Glued P y x := Or.symm h

theorem glued_step {P : Patch} {x y : ℕ × ℕ} (h : Glued P x y) : Glued (step P) x y := by
  unfold Glued at *
  simp only [step, List.mem_append]
  tauto

theorem glued_succ {r : ℕ} {x y : ℕ × ℕ} (h : Glued (patch r) x y) : Glued (patch (r + 1)) x y :=
  glued_step h

theorem glued_le {r r' : ℕ} (hr : r ≤ r') {x y : ℕ × ℕ} (h : Glued (patch r) x y) :
    Glued (patch r') x y := by
  induction r', hr using Nat.le_induction with
  | base => exact h
  | succ r' _ ih => exact glued_succ ih

theorem allLegs_nodup (P : Patch) : (allLegs P).Nodup := by
  unfold allLegs
  have h : List.Pairwise (· ≠ ·) ((List.range P.nT).flatMap fun t => (List.range 6).map fun l => (t, l)) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · have := (List.nodup_range (n := 6)).map (f := fun l => (t, l)) (fun a b h => by simpa using h)
      exact this
    · have h0 : List.Pairwise (· ≠ ·) (List.range P.nT) := List.nodup_range
      refine h0.imp ?_
      intro a b hab x hx y hy hxy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨l, _, rfl⟩ := hx
      obtain ⟨l', _, rfl⟩ := hy
      exact hab (congrArg Prod.fst hxy)
  exact h

theorem mem_allLegs {P : Patch} {x : ℕ × ℕ} : x ∈ allLegs P ↔ x.1 < P.nT ∧ x.2 < 6 := by
  unfold allLegs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨t, ht, l, hl, rfl⟩; exact ⟨ht, hl⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, h2, rfl⟩

theorem pw_mem {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · subst h1; exact Or.inl (h.1 _ h2)
    · subst h2; exact Or.inr (h.1 _ h1)
    · exact ih h.2 h1 h2

section partition
variable {P : Patch} (hP : LegsPartition P)
include hP

theorem legEnds_nodup : (legEnds P).Nodup := hP.nodup_iff.mpr (allLegs_nodup P)

theorem mem_legEnds_iff {x : ℕ × ℕ} : x ∈ legEnds P ↔ x.1 < P.nT ∧ x.2 < 6 := by
  rw [hP.mem_iff, mem_allLegs]

/-- The two pieces of `legEnds`: boundary legs and both ends of every glued edge. -/
theorem legEnds_split :
    List.Pairwise (· ≠ ·) (P.bnd.map leg) ∧
    List.Pairwise (· ≠ ·) (P.internal.flatMap ends) ∧
    ∀ a ∈ P.bnd.map leg, ∀ b ∈ P.internal.flatMap ends, a ≠ b := by
  have h : List.Pairwise (· ≠ ·) (legEnds P) := legEnds_nodup hP
  rw [legEnds_eq, List.pairwise_append] at h
  exact h

theorem ends_pairwise :
    (∀ q ∈ P.internal, List.Pairwise (· ≠ ·) (ends q)) ∧
    P.internal.Pairwise (fun q q' => ∀ x ∈ ends q, ∀ y ∈ ends q', x ≠ y) := by
  have h := (legEnds_split hP).2.1
  rw [List.pairwise_flatMap] at h
  exact h

/-- A leg is an end of at most one glued edge. -/
theorem ends_unique {x : ℕ × ℕ} {q q' : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ P.internal) (hq' : q' ∈ P.internal)
    (hx : x ∈ ends q) (hx' : x ∈ ends q') : q = q' := by
  by_contra hne
  rcases pw_mem (ends_pairwise hP).2 hq hq' hne with h | h
  · exact h x hx x hx' rfl
  · exact h x hx' x hx rfl

theorem ends_ne {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ P.internal) :
    (q.1, q.2.1) ≠ (q.2.2.1, q.2.2.2) := by
  have h := (ends_pairwise hP).1 q hq
  simp only [ends, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
    List.Pairwise.nil] at h
  exact h.1 _ rfl

/-- Partners are unique. -/
theorem glued_unique {x y z : ℕ × ℕ} (hy : Glued P x y) (hz : Glued P x z) : y = z := by
  have key : ∀ {y : ℕ × ℕ}, Glued P x y → ∃ q ∈ P.internal,
      (x = (q.1, q.2.1) ∧ y = (q.2.2.1, q.2.2.2)) ∨ (x = (q.2.2.1, q.2.2.2) ∧ y = (q.1, q.2.1)) := by
    intro y h
    rcases h with h | h
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨q, hq, h1⟩ := key hy
  obtain ⟨q', hq', h2⟩ := key hz
  have hxq : x ∈ ends q := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [ends, h]
  have hxq' : x ∈ ends q' := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [ends, h]
  obtain rfl := ends_unique hP hq hq' hxq hxq'
  have hne := ends_ne hP hq
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · rw [b1, b2]
  · exact absurd (a1.symm.trans a2) hne
  · exact absurd (a2.symm.trans a1) hne
  · rw [b1, b2]

/-- Boundary legs are glued to nothing. -/
theorem not_glued_bnd {b : BLeg} (hb : b ∈ P.bnd) (y : ℕ × ℕ) : ¬ Glued P (leg b) y := by
  intro h
  have h3 := (legEnds_split hP).2.2
  have hb' : leg b ∈ P.bnd.map leg := List.mem_map_of_mem hb
  rcases h with h | h
  · exact h3 _ hb' _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends, leg]⟩) rfl
  · exact h3 _ hb' _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends, leg]⟩) rfl

/-- Glued legs are legs of existing tiles. -/
theorem glued_range {x y : ℕ × ℕ} (h : Glued P x y) :
    (x.1 < P.nT ∧ x.2 < 6) ∧ (y.1 < P.nT ∧ y.2 < 6) := by
  have hm : ∀ z ∈ P.internal.flatMap ends, z.1 < P.nT ∧ z.2 < 6 := fun z hz =>
    (mem_legEnds_iff hP).mp (by rw [legEnds_eq]; exact List.mem_append_right _ hz)
  rcases h with h | h
  · exact ⟨hm _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends]⟩),
      hm _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends]⟩)⟩
  · exact ⟨hm _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends]⟩),
      hm _ (List.mem_flatMap.mpr ⟨_, h, by simp [ends]⟩)⟩

/-- Every leg is a boundary leg or glued. -/
theorem bnd_or_glued {x : ℕ × ℕ} (hx1 : x.1 < P.nT) (hx2 : x.2 < 6) :
    (∃ b ∈ P.bnd, leg b = x) ∨ ∃ y, Glued P x y := by
  have hx : x ∈ legEnds P := (mem_legEnds_iff hP).mpr ⟨hx1, hx2⟩
  rw [legEnds_eq, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with ⟨b, hb, h⟩ | ⟨q, hq, h⟩
  · exact Or.inl ⟨b, hb, h⟩
  · right
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ⟨(q.2.2.1, q.2.2.2), Or.inl (by rw [h]; exact hq)⟩
    · exact ⟨(q.1, q.2.1), Or.inr (by rw [h]; exact hq)⟩

/-- Boundary legs are legs of existing tiles. -/
theorem bnd_range {b : BLeg} (hb : b ∈ P.bnd) : b.1 < P.nT ∧ b.2.1 < 6 := by
  have : leg b ∈ legEnds P := by rw [legEnds_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hb)
  exact (mem_legEnds_iff hP).mp this

end partition

/-! ## The vertex walk -/

/-- The next leg counter-clockwise on the same tile. -/
def rot (x : ℕ × ℕ) : ℕ × ℕ := (x.1, (x.2 + 1) % 6)

theorem rot_inj {x y : ℕ × ℕ} (hx : x.2 < 6) (hy : y.2 < 6) (h : rot x = rot y) : x = y := by
  unfold rot at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext
  · exact h1
  · omega

/-- One turn around a vertex: cross the edge at `x` to its partner `z`, then step to `rot z`. -/
def Step (P : Patch) (x y : ℕ × ℕ) : Prop := ∃ z, Glued P x z ∧ y = rot z

/-- The walk around the start vertex of `x` closes after four turns. -/
def Fan4 (P : Patch) (x : ℕ × ℕ) : Prop :=
  ∃ y1 y2 y3 : ℕ × ℕ, Step P x y1 ∧ Step P y1 y2 ∧ Step P y2 y3 ∧ Step P y3 x

theorem step_step {P : Patch} {x y : ℕ × ℕ} (h : Step P x y) : Step (step P) x y := by
  obtain ⟨z, hz, rfl⟩ := h; exact ⟨z, glued_step hz, rfl⟩

theorem fan4_step {P : Patch} {x : ℕ × ℕ} (h : Fan4 P x) : Fan4 (step P) x := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, c, step_step h1, step_step h2, step_step h3, step_step h4⟩

theorem step_inj {P : Patch} (hP : LegsPartition P) {x x' y : ℕ × ℕ} (h : Step P x y)
    (h' : Step P x' y) : x = x' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', hzz⟩ := h'
  have e : z = z' := rot_inj (glued_range hP hz).2.2 (glued_range hP hz').2.2 hzz
  subst e
  exact glued_unique hP hz.symm hz'.symm

theorem step_unique {P : Patch} (hP : LegsPartition P) {x y y' : ℕ × ℕ} (h : Step P x y)
    (h' : Step P x y') : y = y' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', rfl⟩ := h'
  rw [glued_unique hP hz hz']

/-- If one turn takes `x` to `y` and the walk at `y` closes, so does the walk at `x`. -/
theorem fan4_of_step {P : Patch} (hP : LegsPartition P) {x y : ℕ × ℕ} (h : Step P x y)
    (hy : Fan4 P y) : Fan4 P x := by
  obtain ⟨y1, y2, y3, h1, h2, h3, h4⟩ := hy
  have e : y3 = x := step_inj hP h4 h
  subst e
  exact ⟨y, y1, y2, h, h1, h2, h3⟩

/-! ## Ring index facts (copied from HappyQEC/S4/Ring.lean; new exact forms marked NEW) -/

def oc : RT → ℕ
  | .V => 4
  | .E _ _ => 3

theorem outer_length (i : ℕ) (x : RT) : (outer i x).length = oc x := by cases x <;> rfl

def off (xs : List RT) (j : ℕ) : ℕ := ((xs.take j).map oc).sum

theorem outerOf_length' (i : ℕ) (xs : List RT) : (outerOf i xs).length = (xs.map oc).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [outerOf, outer_length, ih]

theorem off_zero (xs : List RT) : off xs 0 = 0 := by simp [off]

theorem off_cons_succ (x : RT) (xs : List RT) (j : ℕ) : off (x :: xs) (j + 1) = oc x + off xs j := by
  simp [off]

theorem off_succ (xs : List RT) (j : ℕ) (hj : j < xs.length) :
    off xs (j + 1) = off xs j + oc xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [off]
    | succ j =>
      rw [off_cons_succ, off_cons_succ, ih j (by simpa using hj)]
      simp only [List.getElem_cons_succ]; omega

theorem off_length (xs : List RT) : off xs xs.length = (xs.map oc).sum := by
  simp [off]

theorem off_mono (xs : List RT) {j j' : ℕ} (h : j ≤ j') (hj' : j' ≤ xs.length) : off xs j ≤ off xs j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_refl _
  | succ j' hjj' ih =>
    rw [off_succ xs j' (by omega)]
    exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- NEW: the outer legs with their exact vertex counts. -/
theorem outer_getElem_exact (i : ℕ) (x : RT) (k : ℕ) (hk : k < oc x) :
    (outer i x)[k]? = some (i, 2 + k, if k = 0 then 2 else 1) := by
  cases x <;> simp only [oc] at hk <;> interval_cases k <;> simp [outer]

/-- NEW: exact form of `outerOf_getElem?`. -/
theorem outerOf_getElem_exact (i0 : ℕ) (xs : List RT) (j : ℕ) (hj : j < xs.length) (k : ℕ)
    (hk : k < oc xs[j]) :
    (outerOf i0 xs)[off xs j + k]? = some (i0 + j, 2 + k, if k = 0 then 2 else 1) := by
  induction xs generalizing i0 j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      rw [off_zero, Nat.zero_add, outerOf,
        List.getElem?_append_left (by rw [outer_length]; exact hk), outer_getElem_exact i0 x k hk]
      simp
    | succ j =>
      simp only [List.getElem_cons_succ] at hk
      have hm := ih (i0 + 1) j (by simpa using hj) hk
      rw [off_cons_succ, outerOf, Nat.add_assoc,
        List.getElem?_append_right (by rw [outer_length]; omega), outer_length,
        show oc x + (off xs j + k) - oc x = off xs j + k by omega, hm,
        show i0 + 1 + j = i0 + (j + 1) by omega]

theorem off_add_lt (xs : List RT) (j : ℕ) (hj : j < xs.length) (k : ℕ) (hk : k < oc xs[j]) :
    off xs j + k < (xs.map oc).sum := by
  have h1 := off_succ xs j hj
  have h2 := off_mono xs (show j + 1 ≤ xs.length by omega) (le_refl _)
  rw [off_length] at h2
  omega

/-- NEW: every position of the new boundary is an outer leg of exactly one ring tile. -/
theorem pos_decomp (xs : List RT) (p : ℕ) (hp : p < (xs.map oc).sum) :
    ∃ j, ∃ hj : j < xs.length, ∃ k, k < oc xs[j] ∧ p = off xs j + k := by
  have hex : ∃ j, p < off xs (j + 1) ∧ j < xs.length := by
    refine ⟨xs.length - 1, ?_, ?_⟩
    · have hne : xs ≠ [] := by rintro rfl; simp at hp
      have hl : 0 < xs.length := List.length_pos_iff.mpr hne
      rw [show xs.length - 1 + 1 = xs.length by omega, off_length]; exact hp
    · have hne : xs ≠ [] := by rintro rfl; simp at hp
      have hl : 0 < xs.length := List.length_pos_iff.mpr hne
      omega
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j, (p < off xs (j + 1) ∧ j < xs.length) ∧
      ∀ j' < j, ¬ (p < off xs (j' + 1) ∧ j' < xs.length) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j' h => Nat.find_min hex h⟩
  have hlow : off xs j ≤ p := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, off_zero]; exact Nat.zero_le _
    · have hm := hmin (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hm
      by_contra hc
      exact hm ⟨by omega, by omega⟩
  refine ⟨j, hj.2, p - off xs j, ?_, by omega⟩
  have := off_succ xs j hj.2
  omega

theorem radial_mem (n0 : ℕ) (xs : List RT) (j : ℕ) (hj : j < xs.length) :
    (n0 + j, rightLeg xs[j], n0 + (j + 1) % xs.length, 1) ∈ radialOf n0 xs := by
  unfold radialOf
  refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem inward_mem (i0 : ℕ) (xs : List RT) (j : ℕ) (hj : j < xs.length) (t l : ℕ)
    (he : xs[j] = .E t l) : (t, l, i0 + j, 0) ∈ inwardOf i0 xs := by
  induction xs generalizing i0 j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at he
      subst he; simp [inwardOf]
    | succ j =>
      simp only [List.getElem_cons_succ] at he
      have := ih (i0 + 1) j (by simpa using hj) he
      rw [show i0 + (j + 1) = i0 + 1 + j by omega]
      cases x <;> simp [inwardOf, this]

theorem radial_mem_step (P : Patch) (j : ℕ) (hj : j < (ringOf P.bnd).length) :
    (P.nT + j, rightLeg (ringOf P.bnd)[j], P.nT + (j + 1) % (ringOf P.bnd).length, 1) ∈
      (step P).internal := by
  simp only [step, List.mem_append]
  exact Or.inr (radial_mem P.nT (ringOf P.bnd) j hj)

theorem inward_mem_step (P : Patch) (j : ℕ) (hj : j < (ringOf P.bnd).length) (t l : ℕ)
    (he : (ringOf P.bnd)[j] = .E t l) : (t, l, P.nT + j, 0) ∈ (step P).internal := by
  simp only [step, List.mem_append]
  exact Or.inl (Or.inr (inward_mem P.nT (ringOf P.bnd) j hj t l he))

def epos (bs : List BLeg) (b : ℕ) : ℕ := b + nOnes (bs.take (b + 1))

theorem nOnes_cons (x : BLeg) (bs : List BLeg) :
    nOnes (x :: bs) = (if x.2.2 = 1 then 1 else 0) + nOnes bs := by
  obtain ⟨t, l, k⟩ := x; rfl

theorem ringOf_cons (x : BLeg) (bs : List BLeg) :
    ringOf (x :: bs) = (if x.2.2 = 1 then [RT.V, RT.E x.1 x.2.1] else [RT.E x.1 x.2.1]) ++ ringOf bs := by
  obtain ⟨t, l, k⟩ := x; rfl

theorem ringOf_epos (bs : List BLeg) (b : ℕ) (hb : b < bs.length) :
    (ringOf bs)[epos bs b]? = some (.E (bs[b]).1 (bs[b]).2.1) := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons x bs ih =>
    cases b with
    | zero =>
      simp only [epos, List.take_succ_cons, List.take_zero, nOnes_cons, ringOf_cons,
        List.getElem_cons_zero]
      by_cases hk : x.2.2 = 1 <;> simp [hk, nOnes]
    | succ b =>
      have ih' := ih b (by simpa using hb)
      have he : epos (x :: bs) (b + 1) = (if x.2.2 = 1 then 2 else 1) + epos bs b := by
        simp only [epos, List.take_succ_cons, nOnes_cons]
        split_ifs <;> omega
      rw [he, ringOf_cons, List.getElem_cons_succ]
      by_cases hk : x.2.2 = 1
      · simp only [if_pos hk]
        rw [List.getElem?_append_right (by simp), show 2 + epos bs b - [RT.V, RT.E x.1 x.2.1].length
          = epos bs b by simp, ih']
      · simp only [if_neg hk]
        rw [List.getElem?_append_right (by simp), show 1 + epos bs b - [RT.E x.1 x.2.1].length
          = epos bs b by simp, ih']

/-- NEW: a boundary leg whose start vertex has one tile gets a vertex tile just before its edge tile. -/
theorem ringOf_eposV (bs : List BLeg) (b : ℕ) (hb : b < bs.length) (hk : (bs[b]).2.2 = 1) :
    1 ≤ epos bs b ∧ (ringOf bs)[epos bs b - 1]? = some .V := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons x bs ih =>
    cases b with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      simp [epos, nOnes_cons, ringOf_cons, hk, nOnes]
    | succ b =>
      simp only [List.getElem_cons_succ] at hk
      have ih' := ih b (by simpa using hb) hk
      have h1 := ih'.1
      have he : epos (x :: bs) (b + 1) = (if x.2.2 = 1 then 2 else 1) + epos bs b := by
        simp only [epos, List.take_succ_cons, nOnes_cons]
        split_ifs <;> omega
      refine ⟨by rw [he]; split_ifs <;> omega, ?_⟩
      rw [he, ringOf_cons]
      by_cases hk0 : x.2.2 = 1
      · simp only [if_pos hk0]
        rw [show 2 + epos bs b - 1 = 2 + (epos bs b - 1) by omega,
          List.getElem?_append_right (by simp),
          show 2 + (epos bs b - 1) - [RT.V, RT.E x.1 x.2.1].length = epos bs b - 1 by simp, ih'.2]
      · simp only [if_neg hk0]
        rw [show 1 + epos bs b - 1 = 1 + (epos bs b - 1) by omega,
          List.getElem?_append_right (by simp),
          show 1 + (epos bs b - 1) - [RT.E x.1 x.2.1].length = epos bs b - 1 by simp, ih'.2]

theorem epos_lt (bs : List BLeg) (b : ℕ) (hb : b < bs.length) : epos bs b < (ringOf bs).length := by
  have h := ringOf_epos bs b hb
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem epos_getElem (bs : List BLeg) (b : ℕ) (hb : b < bs.length) :
    (ringOf bs)[epos bs b]'(epos_lt bs b hb) = .E (bs[b]).1 (bs[b]).2.1 := by
  have h := ringOf_epos bs b hb
  rw [List.getElem?_eq_getElem (epos_lt bs b hb)] at h
  exact Option.some.inj h

/-- NEW. -/
theorem nOnes_take_succ (bs : List BLeg) (j : ℕ) (hj : j < bs.length) :
    nOnes (bs.take (j + 1)) = nOnes (bs.take j) + (if (bs[j]).2.2 = 1 then 1 else 0) := by
  rw [List.take_succ, nOnes_append, List.getElem?_eq_getElem hj]
  obtain ⟨t, l, k⟩ := bs[j]
  simp [nOnes]

/-- NEW. -/
theorem epos_zero (bs : List BLeg) (h : 0 < bs.length) :
    epos bs 0 = if (bs[0]).2.2 = 1 then 1 else 0 := by
  unfold epos
  rw [nOnes_take_succ bs 0 h]
  simp [nOnes]

/-- NEW. -/
theorem epos_succ_eq (bs : List BLeg) (j : ℕ) (hj : j + 1 < bs.length) :
    epos bs (j + 1) = epos bs j + 1 + (if (bs[j + 1]).2.2 = 1 then 1 else 0) := by
  unfold epos
  rw [nOnes_take_succ bs (j + 1) hj]
  omega

/-- NEW. -/
theorem epos_pred (bs : List BLeg) (j : ℕ) (hpos : 0 < j) (hj : j < bs.length) :
    epos bs j = epos bs (j - 1) + 1 + (if (bs[j]).2.2 = 1 then 1 else 0) := by
  cases j with
  | zero => omega
  | succ j => simpa using epos_succ_eq bs j hj

/-- NEW: the last ring tile is the edge tile of the last boundary leg. -/
theorem epos_last (bs : List BLeg) (h : 0 < bs.length) :
    epos bs (bs.length - 1) = (ringOf bs).length - 1 := by
  unfold epos
  rw [show bs.length - 1 + 1 = bs.length by omega, List.take_length, ringOf_length]
  omega

theorem epos_mono (bs : List BLeg) {i j : ℕ} (h : i ≤ j) (hj : j < bs.length) : epos bs i ≤ epos bs j := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => rw [epos_succ_eq bs j hj]; have := ih (by omega); omega

theorem prev_succ (N j : ℕ) (hj : j < N) : ((j + N - 1) % N + 1) % N = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega), show N - 1 + 1 = N by omega,
      Nat.mod_self]
  · have h1 : (j + N - 1) % N = j - 1 := by
      rw [show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j - 1 < N by omega)
    rw [h1, show j - 1 + 1 = j by omega]
    exact Nat.mod_eq_of_lt hj

theorem prev_eq (N j : ℕ) (hj : j < N) (hpos : 0 < j) : (j + N - 1) % N = j - 1 := by
  rw [show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (show j - 1 < N by omega)

theorem prev_zero (N : ℕ) (hN : 0 < N) : (0 + N - 1) % N = N - 1 := by
  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)

/-- NEW: the ring tile before the edge tile of boundary leg `j`, and the one before that. -/
theorem prev_of_epos (bs : List BLeg) (j : ℕ) (hj : j < bs.length) :
    let m := (ringOf bs).length
    let L := bs.length
    let jp := (j + L - 1) % L
    ((bs[j]).2.2 = 1 → (epos bs j + m - 1) % m = epos bs j - 1 ∧
        (epos bs j - 1 + m - 1) % m = epos bs jp) ∧
    ((bs[j]).2.2 ≠ 1 → (epos bs j + m - 1) % m = epos bs jp) := by
  intro m L jp
  have hL : 0 < L := by omega
  have hm : m = L + nOnes bs := ringOf_length bs
  have hlast := epos_last bs hL
  have hlt := epos_lt bs j hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have hjp : jp = L - 1 := prev_zero L hL
    have h0 := epos_zero bs hL
    rw [hjp, hlast]
    constructor
    · intro hk
      rw [if_pos hk] at h0
      rw [h0]
      refine ⟨?_, ?_⟩
      · rw [show 1 + m - 1 = 0 + m by omega, Nat.add_mod_right]; simp
      · rw [show 1 - 1 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · intro hk
      rw [if_neg hk] at h0
      rw [h0, show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
  · have hjp : jp = j - 1 := prev_eq L j hj hpos
    have hs := epos_pred bs j hpos hj
    rw [hjp]
    constructor
    · intro hk
      rw [if_pos hk] at hs
      refine ⟨?_, ?_⟩
      · rw [show epos bs j + m - 1 = (epos bs j - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [show epos bs j - 1 + m - 1 = (epos bs j - 2) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
    · intro hk
      rw [if_neg hk] at hs
      rw [show epos bs j + m - 1 = (epos bs j - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- NEW: every ring position is an edge tile `epos j`, or the vertex tile just before it. -/
theorem ring_pos (bs : List BLeg) (i : ℕ) (hi : i < (ringOf bs).length) :
    (∃ j, ∃ hj : j < bs.length, i = epos bs j) ∨
    (∃ j, ∃ hj : j < bs.length, (bs[j]).2.2 = 1 ∧ i + 1 = epos bs j) := by
  have hL : 0 < bs.length := by
    rcases Nat.eq_zero_or_pos bs.length with h | h
    · rw [List.length_eq_zero_iff.mp h] at hi; simp [ringOf] at hi
    · exact h
  have hex : ∃ j, i ≤ epos bs j ∧ j < bs.length := by
    refine ⟨bs.length - 1, ?_, by omega⟩
    rw [epos_last bs hL]; omega
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j, (i ≤ epos bs j ∧ j < bs.length) ∧
      ∀ j' < j, ¬ (i ≤ epos bs j' ∧ j' < bs.length) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j' h => Nat.find_min hex h⟩
  have hjL := hj.2
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · have hz := epos_zero bs hL
    subst h0
    by_cases hk : (bs[0]).2.2 = 1
    · rw [if_pos hk] at hz
      rcases Nat.lt_or_ge i 1 with h | h
      · exact Or.inr ⟨0, hL, hk, by omega⟩
      · exact Or.inl ⟨0, hL, by omega⟩
    · rw [if_neg hk] at hz
      exact Or.inl ⟨0, hL, by omega⟩
  · have hlow : epos bs (j - 1) < i := by
      by_contra hc
      exact hmin (j - 1) (by omega) ⟨by omega, by omega⟩
    have hs := epos_pred bs j hpos hjL
    by_cases hk : (bs[j]).2.2 = 1
    · rw [if_pos hk] at hs
      rcases Nat.lt_or_ge i (epos bs j) with h | h
      · exact Or.inr ⟨j, hjL, hk, by omega⟩
      · exact Or.inl ⟨j, hjL, by omega⟩
    · rw [if_neg hk] at hs
      exact Or.inl ⟨j, hjL, by omega⟩

end HappyQEC.Tiling.T1
