/-
  HappyQEC/S4/Window.lean — HaPPY RT for every radius, stage S4.

  The window of three consecutive ring tiles of `step P`, read off the contiguous region
  `A = contiguous n s len` of the new boundary: the outer-leg counts in `A` of the left, middle and
  right tile are window counts `wc` of one of the two shapes of `Local.lean`, with capped
  parameters, so the kernel-checked `table` applies to them.
-/
import HappyQEC.S4.Peel
import HappyQEC.S4.Local

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

open CutBound

section window

variable (P : Patch)

/-- Outer-leg count of ring tile `i` (no bound proof needed). -/
def ocAt (i : ℕ) : ℕ := oc ((ringOf P.bnd).getD i .V)

/-- Ring neighbours. -/
def pv (i : ℕ) : ℕ := (i + (ringOf P.bnd).length - 1) % (ringOf P.bnd).length
def nx (i : ℕ) : ℕ := (i + 1) % (ringOf P.bnd).length

/-- Cyclic position `u + k` on a circle of `n` positions, for `u, k < n`. -/
def pw (n u k : ℕ) : ℕ := if u + k < n then u + k else u + k - n

theorem ocAt_eq (i : ℕ) (hi : i < (ringOf P.bnd).length) : ocAt P i = oc (ringOf P.bnd)[i] := by
  unfold ocAt; rw [List.getD_eq_getElem _ _ hi]

theorem oc_ge (x : RT) : 3 ≤ oc x := by cases x <;> simp [oc]
theorem oc_le (x : RT) : oc x ≤ 4 := by cases x <;> simp [oc]

theorem off_succ' (i : ℕ) (hi : i < (ringOf P.bnd).length) :
    off (ringOf P.bnd) (i + 1) = off (ringOf P.bnd) i + ocAt P i := by
  rw [ocAt_eq P i hi]; exact off_succ _ i hi

theorem sum_oc_le (ys : List RT) : (ys.map oc).sum ≤ 4 * ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := oc_le y; omega

theorem n_le_4N : (step P).bnd.length ≤ 4 * (ringOf P.bnd).length := by
  rw [step_bnd_length]; exact sum_oc_le _

theorem off_N : off (ringOf P.bnd) (ringOf P.bnd).length = (step P).bnd.length := by
  rw [off_length, step_bnd_length]

theorem off_le_n (i : ℕ) (hi : i ≤ (ringOf P.bnd).length) :
    off (ringOf P.bnd) i ≤ (step P).bnd.length := by
  rw [← off_N]; exact off_mono _ hi (le_refl _)

theorem win_pos (j : ℕ) (hj : j < (ringOf P.bnd).length) (hN : 3 ≤ (ringOf P.bnd).length) :
    off (ringOf P.bnd) (pv P j) < (step P).bnd.length ∧
    ocAt P (pv P j) + ocAt P j + ocAt P (nx P j) ≤ (step P).bnd.length ∧
    (∀ k < ocAt P (pv P j), off (ringOf P.bnd) (pv P j) + k =
      pw (step P).bnd.length (off (ringOf P.bnd) (pv P j)) k) ∧
    (∀ k < ocAt P j, off (ringOf P.bnd) j + k =
      pw (step P).bnd.length (off (ringOf P.bnd) (pv P j)) (ocAt P (pv P j) + k)) ∧
    (∀ k < ocAt P (nx P j), off (ringOf P.bnd) (nx P j) + k =
      pw (step P).bnd.length (off (ringOf P.bnd) (pv P j)) (ocAt P (pv P j) + ocAt P j + k)) := by
  set N := (ringOf P.bnd).length with hNdef
  set n := (step P).bnd.length with hndef
  have hoc : ∀ i, 3 ≤ ocAt P i ∧ ocAt P i ≤ 4 := fun i => ⟨oc_ge _, oc_le _⟩
  have hsucc := off_succ' P
  have hNn := off_N P
  have hle := off_le_n P
  have h0 := off_zero (ringOf P.bnd)
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · -- j = 0
    have hp : pv P 0 = N - 1 := by
      unfold pv; rw [← hNdef, show 0 + N - 1 = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hx : nx P 0 = 1 := by unfold nx; rw [← hNdef, Nat.mod_eq_of_lt (by omega)]
    rw [hp, hx]
    have e1 := hsucc (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega, hNn] at e1
    have e2 : off (ringOf P.bnd) 1 = off (ringOf P.bnd) 0 + ocAt P 0 := hsucc 0 (by omega)
    have e3 : off (ringOf P.bnd) 2 = off (ringOf P.bnd) 1 + ocAt P 1 := hsucc 1 (by omega)
    have e4 := hle 2 (by omega)
    have e5 := off_mono (ringOf P.bnd) (show 2 ≤ N - 1 by omega) (by omega)
    have := hoc (N - 1); have := hoc 0; have := hoc 1
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> intro k hk <;> unfold pw <;> split_ifs <;> omega
  rcases Nat.lt_or_ge (j + 1) N with hjN | hjN
  · -- middle
    have hp : pv P j = j - 1 := by
      unfold pv; rw [← hNdef, show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hx : nx P j = j + 1 := by unfold nx; rw [← hNdef, Nat.mod_eq_of_lt hjN]
    rw [hp, hx]
    have e1 := hsucc (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at e1
    have e2 := hsucc j (by omega)
    have e3 : off (ringOf P.bnd) (j + 2) = off (ringOf P.bnd) (j + 1) + ocAt P (j + 1) :=
      hsucc (j + 1) hjN
    have e4 := hle (j + 2) (by omega)
    have := hoc (j - 1); have := hoc j; have := hoc (j + 1)
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> intro k hk <;> unfold pw <;> split_ifs <;> omega
  · -- j = N - 1
    have hjN' : j = N - 1 := by omega
    subst hjN'
    have hp : pv P (N - 1) = N - 2 := by
      unfold pv; rw [← hNdef, show N - 1 + N - 1 = (N - 2) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hx : nx P (N - 1) = 0 := by
      unfold nx; rw [← hNdef, show N - 1 + 1 = N by omega, Nat.mod_self]
    rw [hp, hx]
    have e1 := hsucc (N - 2) (by omega)
    rw [show N - 2 + 1 = N - 1 by omega] at e1
    have e2 := hsucc (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega, hNn] at e2
    have e3 : off (ringOf P.bnd) 1 = off (ringOf P.bnd) 0 + ocAt P 0 := hsucc 0 (by omega)
    have e5 := off_mono (ringOf P.bnd) (show 1 ≤ N - 2 by omega) (by omega)
    have := hoc (N - 2); have := hoc (N - 1); have := hoc 0
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> intro k hk <;> unfold pw <;> split_ifs <;> omega

/-- Relative position of `u` from `s` on the circle. -/
def relp (n s u : ℕ) : ℕ := if s ≤ u then u - s else u + n - s

/-- The window shape parameters (uncapped). -/
def shA (n s len u : ℕ) : ℕ := if relp n s u < len then len - relp n s u else n - relp n s u
def shB (n s len u : ℕ) : ℕ := if relp n s u < len then n - len else len

theorem posIn_contig (s len : ℕ) (hs : s < (step P).bnd.length) (p : ℕ)
    (hp : p < (step P).bnd.length) :
    posIn P (contiguous _ s len) p ↔ InArc (step P).bnd.length s len p := by
  unfold posIn
  constructor
  · rintro ⟨h, hm⟩; exact (mem_contiguous_iff _ s len hs ⟨p, h⟩).mp hm
  · intro h; exact ⟨hp, (mem_contiguous_iff _ s len hs ⟨p, hp⟩).mpr h⟩

theorem posIn_compl (X : Finset (Fin (step P).bnd.length)) (p : ℕ) (hp : p < (step P).bnd.length) :
    posIn P Xᶜ p ↔ ¬ posIn P X p := by
  unfold posIn
  constructor
  · rintro ⟨h, hm⟩ ⟨h', hm'⟩; exact (Finset.mem_compl.mp hm) hm'
  · intro h; exact ⟨hp, Finset.mem_compl.mpr (fun hm => h ⟨hp, hm⟩)⟩

/-- Window count of one tile, uncapped. -/
theorem cnt_eq_wc (s len : ℕ) (hs : s < (step P).bnd.length) (hl : len < (step P).bnd.length)
    (i lo u : ℕ) (hu : u < (step P).bnd.length)
    (hpos : ∀ k < ocAt P i, off (ringOf P.bnd) i + k = pw (step P).bnd.length u (lo + k))
    (hlo : lo + ocAt P i ≤ (step P).bnd.length) :
    cntO P (contiguous _ s len) i (ocAt P i) =
      wc (shapeF (decide (relp (step P).bnd.length s u < len)) (shA (step P).bnd.length s len u)
        (shB (step P).bnd.length s len u)) lo (ocAt P i) := by
  unfold cntO wc
  apply List.countP_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [hpos k hk, decide_eq_true_iff]
  have hpw : pw (step P).bnd.length u (lo + k) < (step P).bnd.length := by
    unfold pw; split_ifs <;> omega
  rw [posIn_contig P s len hs _ hpw]
  have := shape_window (step P).bnd.length s len u (lo + k) hs hl hu (by omega)
  simp only at this
  unfold InArc pw shA shB relp
  rw [this]
  all_goals (split_ifs <;> rfl)

/-- Capping the shape parameters at 13 on windows of length ≤ 12. -/
theorem wc_cap (sh : Bool) (a b lo o : ℕ) (h : lo + o ≤ 12) :
    wc (shapeF sh a b) lo o = wc (shapeF sh (min a 13) (min b 13)) lo o := by
  unfold wc
  apply List.countP_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [shapeF_cap sh a b (lo + k) (by omega)]

/-- Complement counts. -/
theorem cnt_compl (X : Finset (Fin (step P).bnd.length)) (i o : ℕ)
    (h : off (ringOf P.bnd) i + o ≤ (step P).bnd.length) :
    cntO P Xᶜ i o = o - cntO P X i o := by
  unfold cntO
  have e := List.length_eq_countP_add_countP
    (fun k => decide (posIn P X (off (ringOf P.bnd) i + k))) (l := List.range o)
  rw [List.length_range] at e
  have : (List.range o).countP (fun k => decide (posIn P Xᶜ (off (ringOf P.bnd) i + k))) =
      (List.range o).countP (fun k => ¬ decide (posIn P X (off (ringOf P.bnd) i + k))) := by
    apply List.countP_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [decide_eq_true_eq]
    exact posIn_compl P X _ (by omega)
  rw [this]; omega

end window

end S4
end HappyQEC.Tiling
