/-
  HappyQEC/S4/Ring.lean — HaPPY RT for every radius, stage S4.

  Index facts about one layer `step P` (Patch.lean), for any patch `P`:
  * the ring `ringOf P.bnd` is a list of tiles; ring tile `j` has id `P.nT + j`;
  * its outer legs are the boundary legs of `step P` at positions `off xs j + k`, `k < oc xs[j]`,
    with leg number `2 + k`;
  * ring tile `j`'s right leg is glued to leg 1 of ring tile `(j+1) % N`;
  * the edge tile of old boundary leg `b` is ring tile `epos P.bnd b`, glued by its leg 0 to `b`.
-/
import HappyQEC.S6.Assembly

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

/-- Outer-leg count of a ring tile. -/
def oc : RT → ℕ
  | .V => 4
  | .E _ _ => 3

theorem outer_length (i : ℕ) (x : RT) : (outer i x).length = oc x := by cases x <;> rfl

/-- Position of ring tile `j`'s first outer leg in the new boundary. -/
def off (xs : List RT) (j : ℕ) : ℕ := ((xs.take j).map oc).sum

theorem outerOf_length' (i : ℕ) (xs : List RT) : (outerOf i xs).length = (xs.map oc).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [outerOf, ih, outer_length]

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

theorem off_mono (xs : List RT) {j j' : ℕ} (h : j ≤ j') (hj' : j' ≤ xs.length) :
    off xs j ≤ off xs j' := by
  induction j' with
  | zero =>
    have : j = 0 := by omega
    subst this; exact le_refl _
  | succ j' ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_refl _
    · rw [off_succ xs j' (by omega)]
      exact le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

theorem outer_getElem? (i : ℕ) (x : RT) (k : ℕ) (hk : k < oc x) :
    ∃ m, (outer i x)[k]? = some (i, 2 + k, m) := by
  cases x <;> simp only [oc] at hk <;> interval_cases k <;> simp [outer]

theorem outerOf_getElem? (i0 : ℕ) (xs : List RT) (j : ℕ) (hj : j < xs.length) (k : ℕ)
    (hk : k < oc xs[j]) : ∃ m, (outerOf i0 xs)[off xs j + k]? = some (i0 + j, 2 + k, m) := by
  induction xs generalizing i0 j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      obtain ⟨m, hm⟩ := outer_getElem? i0 x k hk
      refine ⟨m, ?_⟩
      rw [off_zero, Nat.zero_add, outerOf,
        List.getElem?_append_left (by rw [outer_length]; exact hk)]
      simpa using hm
    | succ j =>
      simp only [List.getElem_cons_succ] at hk
      obtain ⟨m, hm⟩ := ih (i0 + 1) j (by simpa using hj) hk
      refine ⟨m, ?_⟩
      rw [off_cons_succ, outerOf, Nat.add_assoc,
        List.getElem?_append_right (by rw [outer_length]; omega), outer_length,
        show oc x + (off xs j + k) - oc x = off xs j + k by omega, hm,
        show i0 + 1 + j = i0 + (j + 1) by omega]

/-- Outer legs lie inside the new boundary. -/
theorem off_add_lt (xs : List RT) (j : ℕ) (hj : j < xs.length) (k : ℕ) (hk : k < oc xs[j]) :
    off xs j + k < (xs.map oc).sum := by
  have h1 := off_succ xs j hj
  have h2 := off_mono xs (show j + 1 ≤ xs.length by omega) (le_refl _)
  rw [off_length] at h2
  omega

theorem radial_mem (n0 : ℕ) (xs : List RT) (j : ℕ) (hj : j < xs.length) :
    (n0 + j, rightLeg xs[j], n0 + (j + 1) % xs.length, 1) ∈ radialOf n0 xs := by
  unfold radialOf
  refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hj]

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

/-! ## Edge tiles of old boundary legs -/

/-- Ring position of the edge tile glued to old boundary leg `b`. -/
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

theorem epos_succ (bs : List BLeg) (b : ℕ) (hb : b + 1 < bs.length) :
    epos bs b + 1 ≤ epos bs (b + 1) := by
  unfold epos
  have : nOnes (bs.take (b + 1)) ≤ nOnes (bs.take (b + 1 + 1)) := by
    rw [List.take_succ (i := b + 1), nOnes_append]
    exact Nat.le_add_right _ _
  omega

theorem epos_strictMono (bs : List BLeg) {b b' : ℕ} (h : b < b') (hb' : b' < bs.length) :
    epos bs b < epos bs b' := by
  induction b' with
  | zero => omega
  | succ b' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact lt_of_lt_of_le (ih h (by omega)) (by have := epos_succ bs b' hb'; omega)
    · have := epos_succ bs b hb'; omega

end S4
end HappyQEC.Tiling
