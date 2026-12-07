/- NEGATIVE FIXTURE (bar 3): the challenge for `paths_le_cut` with ONE INEQUALITY CHANGED: `≤` -> `<`.
   `lake comparator` must refuse it against the honest solution `Solution.O288f7234`. -/
import HappyQEC.MinCut
set_option autoImplicit false
section
namespace HappyQEC.MinCut
open HappyQEC.Data
theorem _root_.HappyChallenge.O288f7234.HappyQEC.MinCut.paths_le_cut (A m : Nat) (P : List (List Nat))
    (hw : ∀ p ∈ P, walkOK A p 13 = true) (hd : P.flatten.Nodup) : P.length < cut A m :=
  sorry
end HappyQEC.MinCut
end
