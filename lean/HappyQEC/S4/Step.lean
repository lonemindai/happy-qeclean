/-
  HappyQEC/S4/Step.lean — HaPPY RT for every radius, stage S4.

  Ring colouring and the local tile facts for the induction step (`step_split`, Main.lean): if
  every arc of the boundary of `P` has a peel split, then every arc `A` of the boundary of
  `step P` with `|A| ≥ |Aᶜ|` has one.

  Ring colouring: for X ∈ {A, Aᶜ}, ring tile `j` is X-coloured (`colX`) by the local rule of
  `Local.lean`; the X-coloured ring tiles are peelable from X (`peel_ringSet`).
  * |Aᶜ| ≥ 5: let C = old legs whose edge tile has its middle outer leg in A. C is empty, all, or
    an arc (`preimage_arc`); edge tiles of C are A-coloured, the others Aᶜ-coloured (table), so the
    split of C in `P` lifts (`lift`) on both sides.
  * |Aᶜ| ≤ 4: at most two old legs D have their edge tile's middle leg in Aᶜ, and D is an arc;
    nothing is peelable from D, so the other half of D's split covers every old tile; it lifts
    to the A side, and the remaining edge tiles become A-peelable through their inward leg
    ("late" tiles).
  (The case analysis on |Aᶜ| and the assembly are in Main.lean, `step_split`.)
-/
import HappyQEC.S4.Window

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

open CutBound

section colour

variable (P : Patch)

/-- Outer legs of ring tile `i` in `X`. -/
def cX (X : Finset (Fin (step P).bnd.length)) (i : ℕ) : ℕ := cntO P X i (ocAt P i)

/-- The local colour rule. -/
def colX (X : Finset (Fin (step P).bnd.length)) (i : ℕ) : Bool :=
  inCol (cX P X (pv P i)) (cX P X i) (cX P X (nx P i))

def S1 (X : Finset (Fin (step P).bnd.length)) : Finset ℕ :=
  ((Finset.range (ringOf P.bnd).length).filter fun i => 3 ≤ cX P X i).image (P.nT + ·)

def SR (X : Finset (Fin (step P).bnd.length)) : Finset ℕ :=
  ((Finset.range (ringOf P.bnd).length).filter fun i => colX P X i = true).image (P.nT + ·)

def ringSet (X : Finset (Fin (step P).bnd.length)) : Finset ℕ := S1 P X ∪ SR P X

theorem mem_img (F : Finset ℕ) (i : ℕ) : P.nT + i ∈ F.image (P.nT + ·) ↔ i ∈ F := by
  constructor
  · intro h; obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    have : k = i := by omega
    subst this; exact hk
  · intro h; exact Finset.mem_image.mpr ⟨i, h, rfl⟩

theorem mem_S1 (X : Finset (Fin (step P).bnd.length)) (i : ℕ) (hi : i < (ringOf P.bnd).length)
    (h : 3 ≤ cX P X i) : P.nT + i ∈ S1 P X := by
  unfold S1; rw [mem_img]; simp [hi, h]

theorem mem_SR (X : Finset (Fin (step P).bnd.length)) (i : ℕ) (hi : i < (ringOf P.bnd).length)
    (h : colX P X i = true) : P.nT + i ∈ ringSet P X := by
  unfold ringSet SR; apply Finset.mem_union_right; rw [mem_img]; simp [hi, h]

theorem ringSet_ge (X : Finset (Fin (step P).bnd.length)) : ∀ t ∈ ringSet P X, P.nT ≤ t := by
  intro t ht
  unfold ringSet S1 SR at ht
  rcases Finset.mem_union.mp ht with h | h <;>
    (obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h; omega)

theorem ind_one {p : Prop} [Decidable p] (h : p) : ind p = 1 := by unfold ind; simp [h]

theorem getD_cases (i : ℕ) (hi : i < (ringOf P.bnd).length) :
    (ringOf P.bnd)[i] = .V ∨ ∃ t l, (ringOf P.bnd)[i] = .E t l := by
  cases (ringOf P.bnd)[i] with
  | V => left; rfl
  | E t l => right; exact ⟨t, l, rfl⟩

theorem rc_ring (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length) :
    cX P X j + ind (P.nT + pv P j ∈ S) + ind (P.nT + nx P j ∈ S) ≤ rc (step P) X S (P.nT + j) := by
  unfold cX pv nx
  rw [ocAt_eq P j hj]
  rcases getD_cases P j hj with he | ⟨t, l, he⟩
  · have := rc_ringV P X S j hj he
    have h4 : oc (ringOf P.bnd)[j] = 4 := by simp [he, oc]
    rw [h4]; exact this
  · have := rc_ringE P X S j hj t l he
    have h3 : oc (ringOf P.bnd)[j] = 3 := by simp [he, oc]
    rw [h3]; omega

theorem peel_ringSet (X : Finset (Fin (step P).bnd.length)) :
    Peelable (step P) X (ringSet P X) := by
  have h1 : Peelable (step P) X (∅ ∪ S1 P X) := Peelable.batch Peelable.empty _ (by
    intro t ht
    unfold S1 at ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨by rw [step_nT]; omega, ?_⟩
    have := rc_ring P X ∅ i hi.1; omega)
  rw [Finset.empty_union] at h1
  refine Peelable.batch h1 (SR P X) ?_
  intro t ht
  unfold SR at ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_filter, Finset.mem_range] at hi
  refine ⟨by rw [step_nT]; omega, ?_⟩
  have hr := rc_ring P X (S1 P X) i hi.1
  have hN : 0 < (ringOf P.bnd).length := by omega
  have hp : 3 ≤ cX P X (pv P i) → ind (P.nT + pv P i ∈ S1 P X) = 1 := fun h =>
    ind_one (mem_S1 P X _ (Nat.mod_lt _ hN) h)
  have hn : 3 ≤ cX P X (nx P i) → ind (P.nT + nx P i ∈ S1 P X) = 1 := fun h =>
    ind_one (mem_S1 P X _ (Nat.mod_lt _ hN) h)
  have hc := hi.2
  unfold colX inCol at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h | ⟨h, h' | h'⟩) | ⟨⟨h, h'⟩, h''⟩
  · omega
  · have := hp h'; omega
  · have := hn h'; omega
  · have := hp h'; have := hn h''; omega

end colour

section tile

variable (P : Patch)

/-- **Tile facts** from the kernel-checked table, for ring tile `j` and region `A = (s, len)`. -/
theorem tile_facts (s len : ℕ) (hs : s < (step P).bnd.length) (h0 : 0 < len)
    (hl : len < (step P).bnd.length) (hn : 12 ≤ (step P).bnd.length)
    (j : ℕ) (hj : j < (ringOf P.bnd).length) :
    let n := (step P).bnd.length
    let A := contiguous n s len
    (ocAt P j = 4 → colX P A j = true ∨ colX P Aᶜ j = true) ∧
    (ocAt P j = 3 → InArc n s len (off (ringOf P.bnd) j + 1) → 5 ≤ len → colX P A j = true) ∧
    (ocAt P j = 3 → ¬ InArc n s len (off (ringOf P.bnd) j + 1) → 5 ≤ n - len →
      colX P Aᶜ j = true) ∧
    (ocAt P j = 3 → ¬ InArc n s len (off (ringOf P.bnd) j + 1) → n - len ≤ 4 →
      colX P Aᶜ j = true ∨ (1 ≤ cX P A j ∧ (3 ≤ cX P A (pv P j) ∨ 3 ≤ cX P A (nx P j)))) := by
  intro n A
  have hN : 3 ≤ (ringOf P.bnd).length := by have := n_le_4N P; omega
  obtain ⟨hu, hw, hpp, hpj, hpn⟩ := win_pos P j hj hN
  set u := off (ringOf P.bnd) (pv P j)
  set oL := ocAt P (pv P j)
  set oT := ocAt P j
  set oR := ocAt P (nx P j)
  have hoL : 3 ≤ oL ∧ oL ≤ 4 := ⟨oc_ge _, oc_le _⟩
  have hoT : 3 ≤ oT ∧ oT ≤ 4 := ⟨oc_ge _, oc_le _⟩
  have hoR : 3 ≤ oR ∧ oR ≤ 4 := ⟨oc_ge _, oc_le _⟩
  set sh := decide (relp n s u < len)
  set a := shA n s len u
  set b := shB n s len u
  have cL : cX P A (pv P j) = wc (shapeF sh (min a 13) (min b 13)) 0 oL := by
    unfold cX
    rw [cnt_eq_wc P s len hs hl (pv P j) 0 u hu (by simpa using hpp) (by omega)]
    exact wc_cap _ _ _ _ _ (by omega)
  have cT : cX P A j = wc (shapeF sh (min a 13) (min b 13)) oL oT := by
    unfold cX
    rw [cnt_eq_wc P s len hs hl j oL u hu hpj (by omega)]
    exact wc_cap _ _ _ _ _ (by omega)
  have cR : cX P A (nx P j) = wc (shapeF sh (min a 13) (min b 13)) (oL + oT) oR := by
    unfold cX
    rw [cnt_eq_wc P s len hs hl (nx P j) (oL + oT) u hu hpn (by omega)]
    exact wc_cap _ _ _ _ _ (by omega)
  have hN0 : 0 < (ringOf P.bnd).length := by omega
  have offb : ∀ i < (ringOf P.bnd).length, off (ringOf P.bnd) i + ocAt P i ≤ n := by
    intro i hi
    rw [← off_succ' P i hi]; exact off_le_n P (i + 1) (by omega)
  have bL : cX P Aᶜ (pv P j) = oL - cX P A (pv P j) :=
    cnt_compl P A _ _ (offb _ (Nat.mod_lt _ hN0))
  have bT : cX P Aᶜ j = oT - cX P A j := cnt_compl P A _ _ (offb _ hj)
  have bR : cX P Aᶜ (nx P j) = oR - cX P A (nx P j) :=
    cnt_compl P A _ _ (offb _ (Nat.mod_lt _ hN0))
  -- the middle outer leg
  have hmid : InArc n s len (off (ringOf P.bnd) j + 1) ↔
      shapeF sh (min a 13) (min b 13) (oL + 1) = true := by
    rw [hpj 1 (by omega), ← shapeF_cap sh a b (oL + 1) (by omega)]
    have := shape_window n s len u (oL + 1) hs hl hu (by omega)
    simp only at this
    unfold InArc pw
    rw [this]
    simp only [sh, a, b, shA, shB, relp]
    all_goals (split_ifs <;> rfl)
  -- kinds
  have kL : ocB (decide (oL = 4)) = oL := by
    rcases (show oL = 3 ∨ oL = 4 by omega) with h | h <;> simp [ocB, h]
  have kT : ocB (decide (oT = 4)) = oT := by
    rcases (show oT = 3 ∨ oT = 4 by omega) with h | h <;> simp [ocB, h]
  have kR : ocB (decide (oR = 4)) = oR := by
    rcases (show oR = 3 ∨ oR = 4 by omega) with h | h <;> simp [ocB, h]
  have ht := table (decide (oL = 4)) (decide (oT = 4)) (decide (oR = 4)) sh (min a 13)
    (by omega) (min b 13) (by omega)
  unfold tableAt at ht
  simp only [kL, kT, kR] at ht
  rw [← cL, ← cT, ← cR] at ht
  have colA : colX P A j = inCol (cX P A (pv P j)) (cX P A j) (cX P A (nx P j)) := rfl
  have colB : colX P Aᶜ j = inCol (oL - cX P A (pv P j)) (oT - cX P A j) (oR - cX P A (nx P j)) := by
    unfold colX; rw [bL, bT, bR]
  rw [← colA, ← colB] at ht
  generalize hmb : shapeF sh (min a 13) (min b 13) (oL + 1) = mb at ht hmid
  -- shape parameter facts
  have hb1 : sh = true → b = n - len := by
    intro h; simp only [sh, decide_eq_true_eq] at h; simp only [b, shB, if_pos h]
  have hb2 : sh = false → b = len := by
    intro h; simp only [sh, decide_eq_false_iff_not] at h; simp only [b, shB, if_neg h]
  have ha2 : sh = false → a ≤ n - len := by
    intro h; simp only [sh, decide_eq_false_iff_not] at h
    simp only [a, shA, if_neg h]; omega
  clear_value sh a b
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, or_assoc, and_assoc] at ht
  obtain ⟨hV, hR1, hR2, hB, hLt⟩ := ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h4
    rcases hV with h | h | h
    · omega
    · left; exact h
    · right; exact h
  · intro h3 hm h5
    have hm' := hmid.mp hm
    cases sh with
    | false =>
      rcases hR1 with h | h | h | h | h
      · omega
      · simp [hm'] at h
      · simp at h
      · have := hb2 rfl; omega
      · exact h
    | true =>
      rcases hR2 with h | h | h | h
      · omega
      · simp [hm'] at h
      · simp at h
      · exact h
  · intro h3 hm h5
    have hm' : mb = false := by
      cases mb
      · rfl
      · exact absurd (hmid.mpr rfl) hm
    rcases hB with h | h | ⟨h1, h2⟩ | h
    · omega
    · simp [hm'] at h
    · have := hb1 h1; omega
    · exact h
  · intro h3 hm h4
    have hm' : mb = false := by
      cases mb
      · rfl
      · exact absurd (hmid.mpr rfl) hm
    rcases hLt with h | h | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | h | h
    · omega
    · simp [hm'] at h
    · have := hb1 h1; omega
    · have := ha2 h1; omega
    · have := hb2 h1; omega
    · left; exact h
    · right; exact h

end tile

end S4
end HappyQEC.Tiling
