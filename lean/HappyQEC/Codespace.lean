/-
  HappyQEC/Codespace.lean — the dimension of a QECLean codespace.

  * `stabilizerSum_sq`: `Σ_S · Σ_S = |S| · Σ_S` for QECLean's stabilizer sum `Σ_S = Σ_{g ∈ S} g`.
  * `stabilizerSum_mulVec_of_mem`: on the codespace, `Σ_S v = |S| · v`.
  * `finrank_codespace_mul_card` (**any stabilizer group**): `dim(codespace) · |S| = 2^n`.
    So a group with `|S| = 2^n` has a one-dimensional codespace (`finrank_codespace_eq_one`).
-/
import HappyQEC.Entropy

namespace HappyQEC

open Quantum Quantum.StabilizerGroup Matrix

variable {n : ℕ}

attribute [local instance] Classical.decEq
attribute [local instance] Classical.decPred

/-- the elements of `S`, as a finset (the index set of QECLean's `stabilizerSum`) -/
noncomputable abbrev elems (S : StabilizerGroup n) : Finset (NQubitPauliGroupElement n) :=
  Finset.univ.filter (fun g => g ∈ S.toSubgroup)

lemma stabilizerSum_eq (S : StabilizerGroup n) :
    stabilizerSum S = ∑ g ∈ elems S, g.toMatrix := rfl

lemma stabilizerSum_sq (S : StabilizerGroup n) :
    stabilizerSum S * stabilizerSum S = ((elems S).card : ℂ) • stabilizerSum S := by
  nth_rewrite 1 [stabilizerSum_eq S]
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun g hg => mul_stabilizerSum_eq S g (Finset.mem_filter.mp hg).2),
    Finset.sum_const, Nat.cast_smul_eq_nsmul]

lemma stabilizerSum_mulVec_of_mem (S : StabilizerGroup n) {v : NQubitVec n}
    (hv : v ∈ codespaceSubmodule S) :
    stabilizerSum S *ᵥ v = ((elems S).card : ℂ) • v := by
  rw [stabilizerSum_eq S, Matrix.sum_mulVec,
    Finset.sum_congr rfl (fun g hg => hv g (Finset.mem_filter.mp hg).2), Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

lemma card_elems_pos (S : StabilizerGroup n) : 0 < (elems S).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.toSubgroup.one_mem⟩⟩

/-- **Codespace dimension.** For any QECLean stabilizer group on `n` qubits,
    `dim(codespace S) · |S| = 2^n`. -/
theorem finrank_codespace_mul_card (S : StabilizerGroup n) :
    (Module.finrank ℂ (codespaceSubmodule S) : ℂ) * (elems S).card = 2 ^ n := by
  set N : ℂ := ((elems S).card : ℂ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast (card_elems_pos S).ne'
  set P := N⁻¹ • stabilizerSum S with hP
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, stabilizerSum_sq, smul_smul, mul_assoc, inv_mul_cancel₀ hN0,
      mul_one]
  set f := Matrix.toLin' P with hf
  have hidem : IsIdempotentElem f := by
    show f * f = f
    rw [hf, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPP]
  have hrange : LinearMap.range f = codespaceSubmodule S := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [hf, Matrix.toLin'_apply, hP, Matrix.smul_mulVec]
      exact (codespaceSubmodule S).smul_mem _ (stabilizerSum_mulVec_mem S v)
    · intro v hv
      refine ⟨v, ?_⟩
      rw [hf, Matrix.toLin'_apply, hP, Matrix.smul_mulVec, stabilizerSum_mulVec_of_mem S hv,
        smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have htr : LinearMap.trace ℂ _ f = (Module.finrank ℂ (codespaceSubmodule S) : ℂ) := by
    rw [(LinearMap.IsIdempotentElem.isProj_range f hidem).trace, hrange]
  have htr2 : LinearMap.trace ℂ _ f = N⁻¹ * 2 ^ n := by
    rw [hf, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', hP, Matrix.trace_smul, trace_stabilizerSum, smul_eq_mul]
  rw [← htr, htr2]
  field_simp

/-- A stabilizer group with `2^n` elements has a one-dimensional codespace. -/
theorem finrank_codespace_eq_one (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n) :
    Module.finrank ℂ (codespaceSubmodule S) = 1 := by
  have h := finrank_codespace_mul_card S
  rw [hS] at h
  have h2 : (Module.finrank ℂ (codespaceSubmodule S) : ℂ) = 1 := by
    have hp : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast at h
    exact (mul_eq_right₀ hp).mp h
  exact_mod_cast h2

end HappyQEC
