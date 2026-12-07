/-
  HappyQEC/Spectral.lean — gap 3a(i), the spectral half.

  * `vnEntropy hρ` — the von Neumann entropy (in nats) of a Hermitian matrix `ρ`, from
    mathlib's eigenvalues: `∑ᵢ −λᵢ log λᵢ` (`Real.negMulLog`).
  * `vnEntropy_of_sq`: if `ρ` is Hermitian, `tr ρ = 1` and `ρ² = c·ρ` with `c > 0` (a scaled
    projector), then `S_vN(ρ) = −log c` and `rank ρ · c = 1`.
  * `vnEntropy_eq_stabEntropy`: if moreover `c = |S_A| / 2^|A|` for a QECLean stabilizer group
    `S` and region `A`, then `S_vN(ρ) = stabEntropy S A · log 2`, i.e. the stabilizer entropy
    in bits *is* the von Neumann entropy of `ρ`.

  Not proved here (ledger 3a(i), remaining piece): that the reduced state
  `ρ_A = tr_{Aᶜ} |ψ⟩⟨ψ| / ⟨ψ|ψ⟩` of a stabilizer state `ψ` satisfies
  `ρ_A² = (|S_A| / 2^|A|) · ρ_A` (it is `2^{−|A|} Σ_{g ∈ S_A} g|_A`). That needs a partial
  trace over a subset of qubits, which QECLean and mathlib do not have at this pin.
-/
import Mathlib
import HappyQEC.Entropy

namespace HappyQEC.Spectral

open Matrix HappyQEC Quantum

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **von Neumann entropy** (nats) of a Hermitian matrix: `∑ᵢ −λᵢ log λᵢ` over its eigenvalues -/
noncomputable def vnEntropy {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

/-- Every eigenvalue of a scaled projector `ρ² = c·ρ` is `0` or `c`. -/
lemma eigenvalues_zero_or {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (c : ℝ)
    (h : ρ * ρ = (c : ℂ) • ρ) (i : m) : hρ.eigenvalues i = 0 ∨ hρ.eigenvalues i = c := by
  set v := ⇑(hρ.eigenvectorBasis i) with hvdef
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hρ.eigenvectorBasis.orthonormal.ne_zero i)
  set l := hρ.eigenvalues i with hl
  have h1 : ρ *ᵥ v = (l : ℂ) • v := by
    rw [hvdef, hρ.mulVec_eigenvectorBasis i]
    funext k
    simp [Pi.smul_apply, Complex.real_smul, hl]
  have h2 : (ρ * ρ) *ᵥ v = ((l : ℂ) * l) • v := by
    rw [← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul]
  rw [h, smul_mulVec, h1, smul_smul] at h2
  have h3 : (c : ℂ) * l = (l : ℂ) * l := smul_left_injective ℂ hv h2
  have h4 : c * l = l * l := by exact_mod_cast h3
  have h5 : l * (l - c) = 0 := by linear_combination -h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (by linarith)

/-- **Scaled projectors.** A Hermitian `ρ` with `tr ρ = 1` and `ρ² = c·ρ`, `c > 0`, has
    von Neumann entropy `−log c` and rank `1/c`. -/
theorem vnEntropy_of_sq {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (c : ℝ) (hc : 0 < c)
    (h : ρ * ρ = (c : ℂ) • ρ) (htr : ρ.trace = 1) :
    vnEntropy hρ = -Real.log c ∧ (ρ.rank : ℝ) * c = 1 := by
  set K := Finset.univ.filter (fun i => hρ.eigenvalues i = c) with hK
  have hite : ∀ i, hρ.eigenvalues i = if hρ.eigenvalues i = c then c else 0 := by
    intro i
    rcases eigenvalues_zero_or hρ c h i with h0 | h0
    · simp [h0, hc.ne']
    · simp [h0]
  have hsum : ∑ i, hρ.eigenvalues i = 1 := by
    have ht := hρ.trace_eq_sum_eigenvalues
    rw [htr] at ht
    have := congrArg Complex.re ht
    simpa using this.symm
  have hsumK : ∑ i, hρ.eigenvalues i = K.card * c := by
    rw [Finset.sum_congr rfl (fun i _ => hite i), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
  have hKc : (K.card : ℝ) * c = 1 := by rw [← hsumK, hsum]
  have hrank : ρ.rank = K.card := by
    rw [hρ.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hK]
    rcases eigenvalues_zero_or hρ c h i with h0 | h0
    · simp [h0, hc.ne]
    · simp [h0, hc.ne']
  refine ⟨?_, by rw [hrank]; exact hKc⟩
  unfold vnEntropy
  have hneg : ∀ i, Real.negMulLog (hρ.eigenvalues i) =
      if hρ.eigenvalues i = c then Real.negMulLog c else 0 := by
    intro i
    rcases eigenvalues_zero_or hρ c h i with h0 | h0
    · simp [h0, hc.ne]
    · simp [h0]
  rw [Finset.sum_congr rfl (fun i _ => hneg i), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Real.negMulLog, ← hK]
  calc (K.card : ℝ) * (-c * Real.log c) = -((K.card : ℝ) * c) * Real.log c := by ring
    _ = -Real.log c := by rw [hKc]; ring

variable {n : ℕ}

/-- **Stabilizer entropy is von Neumann entropy (spectral half of 3a(i)).** If a density
    matrix `ρ` (Hermitian, trace 1) satisfies the stabilizer-projector identity
    `ρ² = (|S_A| / 2^|A|) · ρ` for a QECLean stabilizer group `S` and region `A`, then its von
    Neumann entropy is `stabEntropy S A` bits. -/
theorem vnEntropy_eq_stabEntropy (S : StabilizerGroup n) (A : Finset (Fin n))
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hsq : ρ * ρ = (((Nat.card (regionSet S A) : ℝ) / 2 ^ A.card : ℝ) : ℂ) • ρ) :
    vnEntropy hρ = (stabEntropy S A : ℝ) * Real.log 2 := by
  set d := Module.finrank (ZMod 2) S.sympImage -
    Module.finrank (ZMod 2) (S.sympImage.map (zeroCols A)) with hd
  have hcard : Nat.card (regionSet S A) = 2 ^ d := card_regionSet S A
  set c : ℝ := (Nat.card (regionSet S A) : ℝ) / 2 ^ A.card with hcdef
  have hc : 0 < c := by rw [hcdef, hcard]; positivity
  obtain ⟨hS, hr⟩ := vnEntropy_of_sq hρ c hc hsq htr
  -- `rank · c = 1` with `rank ≥ 1` forces `c ≤ 1`, i.e. `d ≤ |A|`
  have hrank_pos : 1 ≤ (ρ.rank : ℝ) := by
    rcases Nat.eq_zero_or_pos ρ.rank with h0 | h0
    · rw [h0] at hr; simp at hr
    · exact_mod_cast h0
  have hc1 : c ≤ 1 := by nlinarith
  have hdA : d ≤ A.card := by
    rw [hcdef, hcard, div_le_one (by positivity)] at hc1
    have : (2 : ℝ) ^ d ≤ 2 ^ A.card := by exact_mod_cast hc1
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  rw [hS, hcdef, hcard, stabEntropy, hcard, Nat.log_pow (by norm_num), Nat.cast_sub hdA,
    Nat.cast_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

end HappyQEC.Spectral
