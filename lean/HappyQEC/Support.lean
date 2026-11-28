/-
  HappyQEC/Support.lean — `regionSet` stated with QECLean's own `support`.

  `regionSet S A` (HappyQEC/Entropy.lean) is written as "in `S` and the identity off `A`".
  QECLean already defines the support of a Pauli group element
  (`NQubitPauliGroupElement.support`, the qubits where the operator is not `I`). This file
  proves the two descriptions agree, so `S_A` and `stabEntropy` are the QECLean notions
  "elements of `S` with support inside `A`".
-/
import HappyQEC.Entropy

namespace HappyQEC

open Quantum Quantum.NQubitPauliGroupElement

variable {n : ℕ}

/-- `S_A` is the set of elements of `S` whose QECLean support lies inside `A`. -/
theorem regionSet_eq_support (S : StabilizerGroup n) (A : Finset (Fin n)) :
    regionSet S A = {g | g ∈ S.toSubgroup ∧ g.support ⊆ A} := by
  ext g
  simp only [regionSet, Set.mem_setOf_eq, Finset.subset_iff, NQubitPauliGroupElement.mem_support]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by by_contra h; exact hi (h2 i h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by by_contra h; exact hi (h2 h)⟩

/-- The stabilizer entropy in QECLean's vocabulary:
    `S(A) = |A| − log₂ |{g ∈ S | support g ⊆ A}|`. -/
theorem stabEntropy_eq_support (S : StabilizerGroup n) (A : Finset (Fin n)) :
    stabEntropy S A = A.card - Nat.log 2 (Nat.card {g | g ∈ S.toSubgroup ∧ g.support ⊆ A}) := by
  rw [stabEntropy, regionSet_eq_support]

end HappyQEC
