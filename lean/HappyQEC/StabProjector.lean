/-
  HappyQEC/StabProjector.lean — gap 3a(i), lemma (ii): the pure-state projector of a
  stabilizer state is the normalized stabilizer sum.

  * `pureDensity ψ = |ψ⟩⟨ψ| / ⟨ψ|ψ⟩` (`vecMulVec ψ (star ψ)` scaled by `(star ψ ⬝ᵥ ψ)⁻¹`);
    Hermitian for every `ψ` (`pureDensity_isHermitian`).
  * `stabilizerSum_conjTranspose`: QECLean's `stabilizerSum S = Σ_{g ∈ S} g` is Hermitian
    (each `gᴴ = g⁻¹`, and `S` is closed under inverses).
  * **Lemma (ii)** `pureDensity_eq_stabilizerSum`: for any QECLean stabilizer group `S` on `n`
    qubits with `|S| = 2^n` and any nonzero `ψ` in its codespace,
    `|ψ⟩⟨ψ| / ⟨ψ|ψ⟩ = 2^{−n} Σ_{g ∈ S} g`.
-/
import HappyQEC.Codespace
import HappyQEC.PartialTrace
import Mathlib.Analysis.RCLike.Basic

namespace HappyQEC.StabProjector

open Quantum Quantum.StabilizerGroup Matrix HappyQEC
open scoped ComplexOrder

variable {n : ℕ}

/-- **The normalized pure-state density matrix** `|ψ⟩⟨ψ| / ⟨ψ|ψ⟩`. -/
noncomputable def pureDensity (ψ : NQubitVec n) : Matrix (NQubitBasis n) (NQubitBasis n) ℂ :=
  (star ψ ⬝ᵥ ψ)⁻¹ • vecMulVec ψ (star ψ)

/-- `|ψ⟩⟨ψ| / ⟨ψ|ψ⟩` is Hermitian (for every `ψ`). -/
theorem pureDensity_isHermitian (ψ : NQubitVec n) : (pureDensity ψ).IsHermitian := by
  rw [Matrix.IsHermitian, pureDensity, conjTranspose_smul, conjTranspose_vecMulVec, star_star,
    star_inv₀, ← star_dotProduct]

/-- The matrix of a Pauli group element is unitary, so its adjoint is its inverse. -/
lemma toMatrix_conjTranspose (g : NQubitPauliGroupElement n) :
    g.toMatrixᴴ = (g⁻¹).toMatrix := by
  have hu : g.toMatrix ∈ Matrix.unitaryGroup (NQubitBasis n) ℂ := by
    rw [← NQubitPauliGroupElement.toGate_val]; exact (NQubitPauliGroupElement.toGate g).2
  rw [NQubitPauliGroupElement.toMatrix_inv,
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hu), Matrix.star_eq_conjTranspose]

/-- QECLean's stabilizer sum is Hermitian. -/
theorem stabilizerSum_conjTranspose (S : StabilizerGroup n) :
    (stabilizerSum S)ᴴ = stabilizerSum S := by
  rw [stabilizerSum_eq, Matrix.conjTranspose_sum]
  simp_rw [toMatrix_conjTranspose]
  exact Finset.sum_equiv (Equiv.inv _)
    (fun g => by
      simp only [elems, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.inv_apply]
      exact inv_mem_iff.symm) (fun g _ => rfl)

/-- **Lemma (ii): the pure-state projector.** For a QECLean stabilizer group `S` on `n` qubits
    with `|S| = 2^n`, and any nonzero vector `ψ` in its codespace,
    `|ψ⟩⟨ψ| / ⟨ψ|ψ⟩ = 2^{−n} Σ_{g ∈ S} g` (QECLean's `stabilizerSum`). -/
theorem pureDensity_eq_stabilizerSum (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) :
    pureDensity ψ = ((2 : ℂ) ^ n)⁻¹ • stabilizerSum S := by
  set P := ((2 : ℂ) ^ n)⁻¹ • stabilizerSum S with hP
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hPψ : P *ᵥ ψ = ψ := by
    rw [hP, smul_mulVec, stabilizerSum_mulVec_of_mem S hψ, hS, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ h2, one_smul]
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_smul, stabilizerSum_conjTranspose]
    congr 1
    simp
  have hne : (⟨ψ, hψ⟩ : codespaceSubmodule S) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hnorm : star ψ ⬝ᵥ ψ ≠ 0 := fun h => h0 (dotProduct_star_self_eq_zero.mp h)
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply]
  have hPv : P *ᵥ v ∈ codespaceSubmodule S := by
    rw [hP, smul_mulVec]
    exact (codespaceSubmodule S).smul_mem _ (stabilizerSum_mulVec_mem S v)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' _ hne).mp (finrank_codespace_eq_one S hS) ⟨_, hPv⟩
  have hc' : P *ᵥ v = c • ψ := (congrArg Subtype.val hc).symm
  have hrow : star ψ ᵥ* P = star ψ := by
    calc star ψ ᵥ* P = star ψ ᵥ* Pᴴ := by rw [hPH]
      _ = star (P *ᵥ ψ) := (star_mulVec P ψ).symm
      _ = star ψ := by rw [hPψ]
  have hinner : star ψ ⬝ᵥ (P *ᵥ v) = star ψ ⬝ᵥ v := by
    rw [dotProduct_mulVec, hrow]
  rw [hc', dotProduct_smul, smul_eq_mul] at hinner
  rw [hc', pureDensity, smul_mulVec, vecMulVec_mulVec, ← hinner]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  field_simp

end HappyQEC.StabProjector
