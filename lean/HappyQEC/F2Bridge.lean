/-
  HappyQEC/F2Bridge.lean — our bitmask helpers are QECLean's `F2Mask` dictionary.

  QECLean ships a packed-`Nat` dictionary for 𝔽₂-chains
  (`Quantum.Stabilizer.Homological.F2Mask`: `chainOfMask`, `bitCount`). The kernel-evaluated
  helpers of this project were written in the first-round version before that module was noticed;
  rather than re-elaborate the 42 RT row modules on a renamed helper, this leaf module proves
  each helper *equal* to the QECLean definition, so every statement that mentions them is a
  statement about QECLean's notions:

  * `vecOf_eq_chainOfMask`: `vecOf k x` (the 𝔽₂ vector of a mask) is QECLean's
    `chainOfMask (Equiv.refl _) x`;
  * `ofRows_row_eq_chainOfMask`: row `i` of the bitmask matrix `ofRows` is
    `chainOfMask` of the `i`-th mask;
  * `popc_eq_bitCount`: `popc n x` (the size of a leg set) is QECLean's `bitCount n x`.
-/
import HappyQEC.RT
import QEC.Stabilizer.Framework.Homological.F2Mask

namespace HappyQEC

open Quantum.Stabilizer.Homological

/-- `vecOf` is QECLean's `F2Mask.chainOfMask` for the identity enumeration of `Fin k`. -/
theorem vecOf_eq_chainOfMask (k x : ℕ) :
    vecOf k x = F2Mask.chainOfMask (Equiv.refl (Fin k)) x := rfl

/-- Row `i` of `ofRows m k rows` is QECLean's `chainOfMask` of the `i`-th mask. -/
theorem ofRows_row_eq_chainOfMask (m k : ℕ) (rows : List ℕ) (i : Fin m) :
    ofRows m k rows i = F2Mask.chainOfMask (Equiv.refl (Fin k)) (rows.getD i 0) := rfl

/-- `popc` (used for `|A|` and in the perfect-tensor bound `2|A| ≤ n`) is QECLean's
    `F2Mask.bitCount`. -/
theorem popc_eq_bitCount (n x : ℕ) : MinCut.popc n x = F2Mask.bitCount n x := by
  rw [popc_eq_sum, F2Mask.bitCount_eq_card, Finset.card_filter]

end HappyQEC
