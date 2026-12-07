/-
  HappyQEC/VonNeumann.lean — gap 3a(i), assembly (iv) and the generic theorem (bar 2).

  * `reducedState A ψ = tr_{Aᶜ} (|ψ⟩⟨ψ| / ⟨ψ|ψ⟩)`, Hermitian for every `ψ`.
  * `ptrace_stabProj`: `tr_{Aᶜ} (2^{−n} Σ_{g∈S} g) = 2^{−|A|} Σ_{g ∈ S_A} g|_A`.
  * `regionSum_sq`: `(Σ_{g∈S_A} g|_A)² = |S_A| · Σ_{g∈S_A} g|_A`, so
    `ρ_A² = (|S_A| / 2^{|A|}) · ρ_A`.
  * **Generic theorem** `vnEntropy_reducedState`: for any QECLean stabilizer group `S` on `n`
    qubits with `|S| = 2^n`, any nonzero `ψ` in its codespace and any region `A`,
    `S_vN(ρ_A) = stabEntropy S A · ln 2`.
-/
import HappyQEC.StabProjector
import HappyQEC.Spectral

namespace HappyQEC.VonNeumann

open Quantum Quantum.StabilizerGroup Matrix HappyQEC HappyQEC.PartialTrace
open HappyQEC.StabProjector HappyQEC.Spectral

variable {n : ℕ}

/-- **The reduced state** `ρ_A = tr_{Aᶜ} |ψ⟩⟨ψ| / ⟨ψ|ψ⟩` on the qubits of `A`. -/
noncomputable def reducedState (A : Finset (Fin n)) (ψ : NQubitVec n) :
    Matrix (A → QubitBasis) (A → QubitBasis) ℂ :=
  ptrace A (pureDensity ψ)

theorem reducedState_isHermitian (A : Finset (Fin n)) (ψ : NQubitVec n) :
    (reducedState A ψ).IsHermitian :=
  ptrace_isHermitian A (pureDensity_isHermitian ψ)

/-- `S_A` as a finset: the elements of `S` that are the identity outside `A` -/
noncomputable abbrev regionElems (S : StabilizerGroup n) (A : Finset (Fin n)) :
    Finset (NQubitPauliGroupElement n) :=
  (elems S).filter (IdOff A)

lemma card_regionElems (S : StabilizerGroup n) (A : Finset (Fin n)) :
    (regionElems S A).card = Nat.card (regionSet S A) := by
  have hset : regionSet S A = ↑(regionElems S A) := by
    ext g
    simp [regionSet, regionElems, elems, IdOff]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- `tr_{Aᶜ} (2^{−n} Σ_{g∈S} g) = 2^{−|A|} Σ_{g ∈ S_A} g|_A`. -/
theorem ptrace_stabProj (S : StabilizerGroup n) (A : Finset (Fin n)) :
    ptrace A (((2 : ℂ) ^ n)⁻¹ • stabilizerSum S) =
      ((2 : ℂ) ^ A.card)⁻¹ • ∑ g ∈ regionElems S A, restrict A g := by
  rw [ptrace_smul, stabilizerSum_eq, ptrace_sum]
  simp_rw [ptrace_pauli]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.smul_sum, smul_smul]
  congr 1
  have hA : A.card ≤ n := by simpa using A.card_le_univ
  have h2 : (2 : ℂ) ^ n = 2 ^ (n - A.card) * 2 ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hA]
  rw [h2]
  field_simp

/-- `(Σ_{g∈S_A} g|_A)² = |S_A| · Σ_{g∈S_A} g|_A`. -/
theorem regionSum_sq (S : StabilizerGroup n) (A : Finset (Fin n)) :
    (∑ g ∈ regionElems S A, restrict A g) * (∑ g ∈ regionElems S A, restrict A g) =
      ((regionElems S A).card : ℂ) • ∑ g ∈ regionElems S A, restrict A g := by
  set T := ∑ g ∈ regionElems S A, restrict A g with hT
  have key : ∀ g ∈ regionElems S A, restrict A g * T = T := by
    intro g hg
    obtain ⟨hgS, hgA⟩ := Finset.mem_filter.mp hg
    have hgS' : g ∈ S.toSubgroup := by
      simp only [elems, Finset.mem_filter, Finset.mem_univ, true_and] at hgS
      exact hgS
    rw [hT, Finset.mul_sum,
      Finset.sum_congr rfl (fun h hh => (restrict_mul A hgA (Finset.mem_filter.mp hh).2).symm)]
    refine Finset.sum_equiv (Equiv.mulLeft g) (fun h => ?_) (fun h _ => rfl)
    simp only [Finset.mem_filter, elems, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    constructor
    · rintro ⟨hS, hA⟩
      exact ⟨S.toSubgroup.mul_mem hgS' hS, idOff_mul A hgA hA⟩
    · rintro ⟨hS, hA⟩
      exact ⟨(S.toSubgroup.mul_mem_cancel_left hgS').mp hS, idOff_of_mul A hgA hA⟩
  calc T * T = ∑ g ∈ regionElems S A, restrict A g * T := by rw [hT, Finset.sum_mul]
    _ = ∑ g ∈ regionElems S A, T := Finset.sum_congr rfl key
    _ = ((regionElems S A).card : ℂ) • T := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- **Stabilizer entropy is the von Neumann entropy of the reduced state (bar 2).** For any
    QECLean stabilizer group `S` on `n` qubits with `|S| = 2^n`, any nonzero vector `ψ` in its
    codespace, and any region `A`, the von Neumann entropy (nats) of
    `ρ_A = tr_{Aᶜ} |ψ⟩⟨ψ| / ⟨ψ|ψ⟩` is `stabEntropy S A · ln 2`. -/
theorem vnEntropy_reducedState (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) (A : Finset (Fin n)) :
    vnEntropy (reducedState_isHermitian A ψ) = (stabEntropy S A : ℝ) * Real.log 2 := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2A : (2 : ℂ) ^ A.card ≠ 0 := pow_ne_zero _ two_ne_zero
  apply vnEntropy_eq_stabEntropy S A
  · rw [reducedState, trace_ptrace, pureDensity_eq_stabilizerSum S hS hψ h0, trace_smul,
      trace_stabilizerSum, smul_eq_mul, inv_mul_cancel₀ h2]
  · rw [reducedState, pureDensity_eq_stabilizerSum S hS hψ h0, ptrace_stabProj,
      smul_mul_smul_comm, regionSum_sq, smul_smul, smul_smul, ← card_regionElems]
    congr 1
    push_cast
    ring

/-- The same, with `|S| = 2^n` stated as QECLean's `Nat.card S.toSubgroup = 2^n`. -/
theorem vnEntropy_reducedState' (S : StabilizerGroup n) (hS : Nat.card S.toSubgroup = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) (A : Finset (Fin n)) :
    vnEntropy (reducedState_isHermitian A ψ) = (stabEntropy S A : ℝ) * Real.log 2 := by
  refine vnEntropy_reducedState S ?_ hψ h0 A
  have hset : (S.toSubgroup : Set (NQubitPauliGroupElement n)) = ↑(elems S) := by
    ext g; simp [elems]
  rw [← hS, ← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

end HappyQEC.VonNeumann
