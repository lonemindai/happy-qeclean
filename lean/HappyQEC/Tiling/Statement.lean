/-
  HappyQEC/Tiling/Statement.lean — every-radius tiling.

  **The frozen statement, as Lean definitions. It is NOT proved here** (it is the target of
  stages S1..S6). Everything below is definitions plus non-vacuity checks at radius 0.

  For every radius `r`, on the patch `patch r` (Patch.lean), with the six-qubit perfect
  stabilizer state of HaPPY eq. (A.5) (`gens513`, tied to QECLean's five-qubit code by the
  parent's `tile_matches_fiveQubit`) on every tile, legs in the tile's leg order:

  * a *choice* picks, for every tile, a subset of its 6 generators; their product has, on leg
    `(t, l)`, the X bit and Z bit `legBits`;
  * the choice is *matched* if the X and Z bits agree on the two ends of every glued edge
    (the stabilizer-contraction rule, `TN.contract_fixed` of the parent, signs dropped);
  * `bdyGroup` = the boundary restrictions of matched choices (sign-free stabilizer group of
    the contracted boundary state);
  * `stabEntropyP A = |A| − log₂ |{g ∈ bdyGroup supported in A}|` (the parent's
    `stabEntropy` formula);
  * `cutValue A m` = glued edges with exactly one end in the tile set `m` plus boundary legs
    whose tile is on the other side from the leg (`m` = A's side), as in the parent's `cut`;
  * `IsMinCutP A c`: every tile subset cuts at least `c` legs, and one cuts exactly `c`.

  `HappyRTAllRadii`: for every `r` and every contiguous boundary region `A` (legs
  `s, s+1, …, s+len−1` mod `n`, `0 < len < n`), `IsMinCutP A (stabEntropyP A)`.
-/
import HappyQEC.Tiling.Patch
import HappyQEC.Contracted

namespace HappyQEC.Tiling

open HappyQEC

/-- X bit and Z bit, on leg `l` of tile `t`, of the product of the generators chosen on `t`. -/
def legBits (P : Patch) (c : Fin P.nT → Fin 6 → Bool) (t l : ℕ) : Bool × Bool :=
  if h : t < P.nT then
    ((List.finRange 6).foldl (fun acc j => xor acc (c ⟨t, h⟩ j && (gens513.getD j (0, 0)).1.testBit l)) false,
     (List.finRange 6).foldl (fun acc j => xor acc (c ⟨t, h⟩ j && (gens513.getD j (0, 0)).2.testBit l)) false)
  else (false, false)

/-- The product agrees (X and Z) on both ends of every glued edge. -/
def Matched (P : Patch) (c : Fin P.nT → Fin 6 → Bool) : Prop :=
  ∀ q ∈ P.internal, legBits P c q.1 q.2.1 = legBits P c q.2.2.1 q.2.2.2

instance (P : Patch) (c : Fin P.nT → Fin 6 → Bool) : Decidable (Matched P c) := by
  unfold Matched; infer_instance

/-- Boundary restriction: the (X, Z) bits on boundary leg `b`. -/
def restrictB (P : Patch) (c : Fin P.nT → Fin 6 → Bool) : Fin P.bnd.length → Bool × Bool :=
  fun b => legBits P c (P.bnd.get b).1 (P.bnd.get b).2.1

/-- Sign-free stabilizer group of the contracted boundary state, as a finite set. -/
def bdyGroup (P : Patch) : Finset (Fin P.bnd.length → Bool × Bool) :=
  (Finset.univ.filter fun c => Matched P c).image (restrictB P)

/-- Supported in `A`: identity on every boundary leg outside `A`. -/
def SupportedIn {n : ℕ} (A : Finset (Fin n)) (v : Fin n → Bool × Bool) : Prop :=
  ∀ b, b ∉ A → v b = (false, false)

instance {n : ℕ} (A : Finset (Fin n)) (v : Fin n → Bool × Bool) : Decidable (SupportedIn A v) := by
  unfold SupportedIn; infer_instance

/-- `S(A) = |A| − log₂ |S_A|`. -/
def stabEntropyP (P : Patch) (A : Finset (Fin P.bnd.length)) : ℕ :=
  A.card - Nat.log 2 ((bdyGroup P).filter (SupportedIn A)).card

/-- Cut value of the tile set `m` (A's side). -/
def cutValue (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ) : ℕ :=
  (P.internal.filter fun q => decide (q.1 ∈ m) != decide (q.2.2.1 ∈ m)).length +
  (Finset.univ.filter fun b : Fin P.bnd.length => decide ((P.bnd.get b).1 ∈ m) != decide (b ∈ A)).card

/-- `c` is the minimum cut of `A`: every tile subset cuts at least `c` legs, one cuts exactly `c`. -/
def IsMinCutP (P : Patch) (A : Finset (Fin P.bnd.length)) (c : ℕ) : Prop :=
  (∀ m ∈ (Finset.range P.nT).powerset, c ≤ cutValue P A m) ∧
  ∃ m ∈ (Finset.range P.nT).powerset, cutValue P A m = c

instance (P : Patch) (A : Finset (Fin P.bnd.length)) (c : ℕ) : Decidable (IsMinCutP P A c) := by
  unfold IsMinCutP; infer_instance

/-- The contiguous region of `len` boundary legs starting at leg `s` (cyclically). -/
def contiguous (n s len : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun b => ((b : ℕ) + n - s) % n < len

/-- **THE FROZEN WALL-3 STATEMENT (not proved).** For every radius `r` and every contiguous
    boundary region `A` of the radius-`r` HaPPY hexagon patch, the stabilizer entropy of the
    contracted boundary state on `A` equals the minimum cut of `A`. -/
def HappyRTAllRadii : Prop :=
  ∀ r s len, s < (patch r).bnd.length → 0 < len → len < (patch r).bnd.length →
    IsMinCutP (patch r) (contiguous _ s len) (stabEntropyP (patch r) (contiguous _ s len))

/-- The same statement at one radius (decidable; checked below for `r = 0`). -/
def HappyRTAt (r : ℕ) : Prop :=
  ∀ s < (patch r).bnd.length, ∀ len < (patch r).bnd.length, 0 < len →
    IsMinCutP (patch r) (contiguous _ s len) (stabEntropyP (patch r) (contiguous _ s len))

theorem happyRTAllRadii_iff : HappyRTAllRadii ↔ ∀ r, HappyRTAt r := by
  unfold HappyRTAllRadii HappyRTAt
  exact ⟨fun h r s hs len hl h0 => h r s len hs h0 hl, fun h r s len hs h0 hl => h r s hs len hl h0⟩

/-- **Non-vacuity at radius 0** (kernel check): on the one-tile patch the frozen statement holds,
    with entropies `min(len, 6 − len)`. -/
theorem happyRTAt_zero : HappyRTAt 0 := by unfold HappyRTAt; decide +kernel

end HappyQEC.Tiling
