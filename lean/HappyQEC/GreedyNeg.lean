/-
  HappyQEC/GreedyNeg.lean — negative control: the "at least half" rule matters.

  `greedyS` is the same algorithm with a STRICT majority rule (absorb a tile only if MORE than
  half of its legs are held). The kernel shows it misses the min cut:
  * `strict_not_mincut`: on the region of boundary legs 0–5 the strict variant stops with a cut
    of 6 legs, while the min cut is 4;
  * `strict_count`: the strict cut differs from the greedy cut on exactly 138 of the 1722
    contiguous regions (42 per-row kernel counts `strict_rowSS`); `GreedyAll.strictBad_iff`
    shows these are exactly the regions where the strict cut is not the min cut.
  So the 1722 checks of `GreedyAll` are not vacuous: a one-symbol change to the rule breaks them.
  This module imports only `GreedyHappy` (no Mathlib-wide import), to keep kernel memory low.
-/
import HappyQEC.GreedyHappy

set_option maxRecDepth 100000

namespace HappyQEC.GreedyHappy
open HappyQEC.Greedy HappyQEC.MinCut

/-- the greedy output uses only tiles `0 … 12`, so it is one of the 2^13 partitions -/
theorem greedy_lt (A : Nat) : happyNet.greedy A < 2 ^ 13 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (happyNet.greedy A).testBit i
  · rfl
  · have := happyNet.reach_bounded A (happyNet.greedy_reach A) i h
    rw [happyNet_nT] at this
    omega

noncomputable section

/-- strict-majority variant of `Net.absorbable` (`<` instead of `≤`) -/
def absorbableS (N : Net) (A W t : Nat) : Bool :=
  decide (t < N.nT) && !W.testBit t && decide (N.deg t < 2 * N.held A W t)

def nextS (N : Net) (A W : Nat) : Option Nat :=
  ((List.range N.nT).find? (absorbableS N A W)).map (fun t => W ||| 2 ^ t)

def runS (N : Net) (A : Nat) : Nat → Nat → Nat
  | 0, W => W
  | k + 1, W => match nextS N A W with
    | none => W
    | some W' => runS N A k W'

/-- the strict-majority greedy output -/
def greedyS (N : Net) (A : Nat) : Nat := runS N A (N.nT + 1) 0

theorem strict_region0_6 :
    happyNet.cutSize (interval 0 6) (greedyS happyNet (interval 0 6)) = 6 := by decide +kernel

theorem greedy_region0_6 :
    happyNet.cutSize (interval 0 6) (happyNet.greedy (interval 0 6)) = 4 := by decide +kernel

/-- **Negative control.** On region {0,…,5} the strict-majority cut is not the min cut. -/
theorem strict_not_mincut :
    ¬ IsMinCut (interval 0 6) (happyNet.cutSize (interval 0 6) (greedyS happyNet (interval 0 6))) := by
  rw [strict_region0_6]
  intro h
  have h1 := h.1 (happyNet.greedy (interval 0 6)) (greedy_lt _)
  rw [cut_eq, greedy_region0_6] at h1
  omega

/-- region `(s, len)` where the strict cut differs from the greedy cut -/
def strictBad (s len : Nat) : Bool :=
  happyNet.cutSize (interval s len) (greedyS happyNet (interval s len)) !=
    happyNet.cutSize (interval s len) (happyNet.greedy (interval s len))

/-- number of `i < n` with `p i` -/
def cntBelow (n : Nat) (p : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => ih + if p i then 1 else 0) n

/-- number of lengths `1 … 41` at start `s` where the strict cut differs from the greedy cut -/
def strictRow (s : Nat) : Nat := cntBelow 41 (fun j => strictBad s (j + 1))

theorem strict_row00 : strictRow 0 = 2 := by decide +kernel
theorem strict_row01 : strictRow 1 = 8 := by decide +kernel
theorem strict_row02 : strictRow 2 = 2 := by decide +kernel
theorem strict_row03 : strictRow 3 = 1 := by decide +kernel
theorem strict_row04 : strictRow 4 = 5 := by decide +kernel
theorem strict_row05 : strictRow 5 = 3 := by decide +kernel
theorem strict_row06 : strictRow 6 = 2 := by decide +kernel
theorem strict_row07 : strictRow 7 = 2 := by decide +kernel
theorem strict_row08 : strictRow 8 = 8 := by decide +kernel
theorem strict_row09 : strictRow 9 = 2 := by decide +kernel
theorem strict_row10 : strictRow 10 = 1 := by decide +kernel
theorem strict_row11 : strictRow 11 = 5 := by decide +kernel
theorem strict_row12 : strictRow 12 = 3 := by decide +kernel
theorem strict_row13 : strictRow 13 = 2 := by decide +kernel
theorem strict_row14 : strictRow 14 = 2 := by decide +kernel
theorem strict_row15 : strictRow 15 = 8 := by decide +kernel
theorem strict_row16 : strictRow 16 = 2 := by decide +kernel
theorem strict_row17 : strictRow 17 = 1 := by decide +kernel
theorem strict_row18 : strictRow 18 = 5 := by decide +kernel
theorem strict_row19 : strictRow 19 = 3 := by decide +kernel
theorem strict_row20 : strictRow 20 = 2 := by decide +kernel
theorem strict_row21 : strictRow 21 = 2 := by decide +kernel
theorem strict_row22 : strictRow 22 = 8 := by decide +kernel
theorem strict_row23 : strictRow 23 = 2 := by decide +kernel
theorem strict_row24 : strictRow 24 = 1 := by decide +kernel
theorem strict_row25 : strictRow 25 = 5 := by decide +kernel
theorem strict_row26 : strictRow 26 = 3 := by decide +kernel
theorem strict_row27 : strictRow 27 = 2 := by decide +kernel
theorem strict_row28 : strictRow 28 = 2 := by decide +kernel
theorem strict_row29 : strictRow 29 = 8 := by decide +kernel
theorem strict_row30 : strictRow 30 = 2 := by decide +kernel
theorem strict_row31 : strictRow 31 = 1 := by decide +kernel
theorem strict_row32 : strictRow 32 = 5 := by decide +kernel
theorem strict_row33 : strictRow 33 = 3 := by decide +kernel
theorem strict_row34 : strictRow 34 = 2 := by decide +kernel
theorem strict_row35 : strictRow 35 = 2 := by decide +kernel
theorem strict_row36 : strictRow 36 = 8 := by decide +kernel
theorem strict_row37 : strictRow 37 = 2 := by decide +kernel
theorem strict_row38 : strictRow 38 = 1 := by decide +kernel
theorem strict_row39 : strictRow 39 = 5 := by decide +kernel
theorem strict_row40 : strictRow 40 = 3 := by decide +kernel
theorem strict_row41 : strictRow 41 = 2 := by decide +kernel

/-- **The strict variant differs from the greedy cut on exactly 138 of the 1722 regions.** -/
theorem strict_count :
    strictRow 0 + strictRow 1 + strictRow 2 + strictRow 3 + strictRow 4 + strictRow 5 + strictRow 6 + strictRow 7 + strictRow 8 + strictRow 9 + strictRow 10 + strictRow 11 + strictRow 12 + strictRow 13 + strictRow 14 + strictRow 15 + strictRow 16 + strictRow 17 + strictRow 18 + strictRow 19 + strictRow 20 + strictRow 21 + strictRow 22 + strictRow 23 + strictRow 24 + strictRow 25 + strictRow 26 + strictRow 27 + strictRow 28 + strictRow 29 + strictRow 30 + strictRow 31 + strictRow 32 + strictRow 33 + strictRow 34 + strictRow 35 + strictRow 36 + strictRow 37 + strictRow 38 + strictRow 39 + strictRow 40 + strictRow 41 = 138 := by
  rw [strict_row00, strict_row01, strict_row02, strict_row03, strict_row04, strict_row05, strict_row06, strict_row07, strict_row08, strict_row09, strict_row10, strict_row11, strict_row12, strict_row13, strict_row14, strict_row15, strict_row16, strict_row17, strict_row18, strict_row19, strict_row20, strict_row21, strict_row22, strict_row23, strict_row24, strict_row25, strict_row26, strict_row27, strict_row28, strict_row29, strict_row30, strict_row31, strict_row32, strict_row33, strict_row34, strict_row35, strict_row36, strict_row37, strict_row38, strict_row39, strict_row40, strict_row41]

end
end HappyQEC.GreedyHappy
