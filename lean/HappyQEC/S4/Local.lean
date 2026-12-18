/-
  HappyQEC/S4/Local.lean — HaPPY RT for every radius, stage S4.

  **The local colouring table.** Three consecutive ring tiles (left, middle, right) with 3 or 4
  outer legs each read a window of at most 12 consecutive boundary legs. On that window, the
  indicator "leg is in the contiguous region A" has one of two shapes (`shape_window`):
  * shape 1 (`sh = true`):  `k < a ∨ a + b ≤ k`, with `b = n − len` (the window starts in A);
  * shape 2 (`sh = false`): `a ≤ k < a + b`, with `b = len` (the window starts outside A).
  Ring colour rule for a colour X ∈ {A, Aᶜ}: the middle tile is X-coloured (`inX`) if it has
  ≥ 3 outer legs in X, or ≥ 2 and a neighbour with ≥ 3, or ≥ 1 and both neighbours with ≥ 3.
  `table` checks, by kernel evaluation over every shape with `a, b ≤ 13`, the four facts used by
  the S4 step (V tiles always coloured; an edge tile whose middle outer leg is in A is A-coloured;
  in Aᶜ is Aᶜ-coloured when |Aᶜ| ≥ 5; and the late-tile fact when |Aᶜ| ≤ 4).
-/
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

/-- The two window shapes. -/
def shapeF (sh : Bool) (a b k : ℕ) : Bool :=
  if sh then (decide (k < a) || decide (a + b ≤ k)) else (decide (a ≤ k) && decide (k < a + b))

/-- Window count: positions `lo, …, lo + o − 1` where `f` holds. -/
def wc (f : ℕ → Bool) (lo o : ℕ) : ℕ := (List.range o).countP fun k => f (lo + k)

/-- Outer-leg count from the tile kind (`true` = vertex tile, 4 legs). -/
def ocB (v : Bool) : ℕ := if v then 4 else 3

/-- Colour rule for colour counts `cL cT cR` of the left, middle and right tile. -/
def inCol (cL cT cR : ℕ) : Bool :=
  decide (3 ≤ cT) || (decide (2 ≤ cT) && (decide (3 ≤ cL) || decide (3 ≤ cR))) ||
    (decide (1 ≤ cT) && decide (3 ≤ cL) && decide (3 ≤ cR))

/-- The table, for one window: kinds `vL vT vR`, shape `sh a b`. -/
def tableAt (vL vT vR sh : Bool) (a b : ℕ) : Bool :=
  let f := shapeF sh a b
  let oL := ocB vL
  let oT := ocB vT
  let oR := ocB vR
  let cL := wc f 0 oL
  let cT := wc f oL oT
  let cR := wc f (oL + oT) oR
  let inR := inCol cL cT cR
  let inB := inCol (oL - cL) (oT - cT) (oR - cR)
  let mid := f (oL + 1)
  -- LV
  (!vT || inR || inB) &&
  -- Lred
  (vT || !mid || (sh || decide (b < 5)) || inR) && (vT || !mid || !sh || inR) &&
  -- Lblue
  (vT || mid || (sh && decide (b < 5)) || inB) &&
  -- Llate
  (vT || mid || (sh && decide (5 ≤ b)) || (!sh && (decide (5 ≤ a) || decide (b + 4 < oL + oT + oR))) ||
    inB || (decide (1 ≤ cT) && (decide (3 ≤ cL) || decide (3 ≤ cR))))

theorem table : ∀ vL vT vR sh : Bool, ∀ a < 14, ∀ b < 14, tableAt vL vT vR sh a b = true := by
  decide +kernel

theorem shapeF_true (sh : Bool) (a b k : ℕ) :
    shapeF sh a b k = true ↔
      (sh = true ∧ (k < a ∨ a + b ≤ k)) ∨ (sh = false ∧ a ≤ k ∧ k < a + b) := by
  cases sh <;> simp [shapeF]

/-- Capping: on windows of length ≤ 12 the shape depends on `a, b` only through `min _ 13`. -/
theorem shapeF_cap (sh : Bool) (a b k : ℕ) (hk : k < 13) :
    shapeF sh a b k = shapeF sh (min a 13) (min b 13) k := by
  apply Bool.eq_iff_iff.mpr
  rw [shapeF_true, shapeF_true]
  cases sh <;> simp only [Bool.true_eq_false, Bool.false_eq_true, true_and, false_and, or_false,
    false_or] <;> omega

/-- **Window shapes.** For `u < n`, `0 < len < n` and `k < n`, membership of position
    `(u + k) % n` in the arc `(s, len)`, given `u`'s relative position `ρ = (u + n − s) % n`. -/
theorem shape_window (n s len u k : ℕ) (hs : s < n) (hl : len < n) (hu : u < n) (hk : k < n) :
    let ρ := if s ≤ u then u - s else u + n - s
    let p := if u + k < n then u + k else u + k - n
    (((s ≤ p ∧ p < s + len) ∨ (p + n < s + len)) ↔
      shapeF (decide (ρ < len)) (if ρ < len then len - ρ else n - ρ)
        (if ρ < len then n - len else len) k = true) := by
  intro ρ p
  rw [shapeF_true]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ρ, p]
  split_ifs <;> omega

end S4
end HappyQEC.Tiling
