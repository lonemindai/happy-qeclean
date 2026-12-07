/-
  HappyQEC/PartialTrace.lean — gap 3a(i), lemmas (i) and (iii): a partial trace over a subset
  of qubits, for any `n` and any region `A`, and the partial trace of a Pauli.

  * `split A : NQubitBasis n ≃ (A → QubitBasis) × ({i // i ∉ A} → QubitBasis)` — the reindex
    of the computational basis into the qubits of `A` and the qubits outside `A` (mathlib's
    `Equiv.piEquivPiSubtypeProd`).
  * `ptrace A M` — the partial trace over the qubits outside `A`:
    `(tr_{Aᶜ} M)(a, a') = Σ_c M((a,c), (a',c))`. Linear (`ptrace_add`, `ptrace_smul`,
    `ptrace_sum`), trace-preserving (`trace_ptrace`), and Hermitian on Hermitian input
    (`ptrace_isHermitian`).
  * `embed A X = X ⊗ 1_{Aᶜ}` (in the `split` coordinates). Multiplicative (`embed_mul`),
    `tr_{Aᶜ} (X ⊗ 1) = 2^{|Aᶜ|} X` (`ptrace_embed`), injective (`embed_injective`).
  * `restrict A g` — the matrix of the Pauli group element `g` restricted to the qubits of `A`
    (phase included): `i^k · ⊗_{i∈A} g_i`.
  * **Lemma (iii)** `ptrace_pauli`: `tr_{Aᶜ} g = 2^{n−|A|} · g|_A` if `g` is the identity on
    every qubit outside `A`, and `0` otherwise.
  * `toMatrix_eq_embed`: a Pauli that is the identity outside `A` is `g|_A ⊗ 1`; hence
    `restrict_mul`: restriction is multiplicative on such Paulis.
-/
import Mathlib.LinearAlgebra.Matrix.Hermitian
import HappyQEC.Entropy

namespace HappyQEC.PartialTrace

open Quantum Matrix

variable {n : ℕ}

/-! ## The reindex and the partial trace -/

/-- **The reindex (lemma (i)).** A basis label of `n` qubits is a pair: the bits on the
    qubits of `A`, and the bits on the qubits outside `A`. -/
def split (A : Finset (Fin n)) :
    NQubitBasis n ≃ (A → QubitBasis) × ({i : Fin n // i ∉ A} → QubitBasis) :=
  Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => QubitBasis)

/-- the basis label with bits `a` on `A` and `c` outside `A` -/
abbrev join (A : Finset (Fin n)) (a : A → QubitBasis) (c : {i : Fin n // i ∉ A} → QubitBasis) :
    NQubitBasis n :=
  (split A).symm (a, c)

@[simp] lemma join_in (A : Finset (Fin n)) (a : A → QubitBasis) (c) (i : A) :
    join A a c i = a i := by
  simp [join, split, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]

@[simp] lemma join_out (A : Finset (Fin n)) (a : A → QubitBasis) (c)
    (i : {i : Fin n // i ∉ A}) : join A a c i = c i := by
  simp [join, split, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]

/-- **Partial trace over the qubits outside `A` (lemma (i)).** -/
def ptrace (A : Finset (Fin n)) (M : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    Matrix (A → QubitBasis) (A → QubitBasis) ℂ :=
  fun a a' => ∑ c, M (join A a c) (join A a' c)

lemma ptrace_add (A : Finset (Fin n)) (M N : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    ptrace A (M + N) = ptrace A M + ptrace A N := by
  ext a a'; simp [ptrace, Finset.sum_add_distrib]

lemma ptrace_smul (A : Finset (Fin n)) (r : ℂ) (M : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    ptrace A (r • M) = r • ptrace A M := by
  ext a a'; simp [ptrace, Finset.mul_sum]

lemma ptrace_sum {ι : Type*} (A : Finset (Fin n)) (s : Finset ι)
    (M : ι → Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    ptrace A (∑ i ∈ s, M i) = ∑ i ∈ s, ptrace A (M i) := by
  ext a a'
  simp only [ptrace, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- The partial trace preserves the trace. -/
theorem trace_ptrace (A : Finset (Fin n)) (M : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    (ptrace A M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, ptrace]
  rw [← Fintype.sum_prod_type' (fun a c => M (join A a c) (join A a c))]
  exact Equiv.sum_comp (split A).symm (fun x => M x x)

lemma ptrace_conjTranspose (A : Finset (Fin n)) (M : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) :
    (ptrace A M)ᴴ = ptrace A Mᴴ := by
  ext a a'
  simp [ptrace, Matrix.conjTranspose_apply, star_sum]

/-- The partial trace of a Hermitian matrix is Hermitian. -/
theorem ptrace_isHermitian (A : Finset (Fin n)) {M : Matrix (NQubitBasis n) (NQubitBasis n) ℂ}
    (hM : M.IsHermitian) : (ptrace A M).IsHermitian := by
  rw [Matrix.IsHermitian, ptrace_conjTranspose, hM.eq]

/-! ## Embedding `X ↦ X ⊗ 1_{Aᶜ}` -/

/-- `X ⊗ 1` on the qubits outside `A` -/
def embed (A : Finset (Fin n)) (X : Matrix (A → QubitBasis) (A → QubitBasis) ℂ) :
    Matrix (NQubitBasis n) (NQubitBasis n) ℂ :=
  fun x y => if (split A x).2 = (split A y).2 then X (split A x).1 (split A y).1 else 0

lemma embed_join (A : Finset (Fin n)) (X : Matrix (A → QubitBasis) (A → QubitBasis) ℂ)
    (a a' c c') : embed A X (join A a c) (join A a' c') = if c = c' then X a a' else 0 := by
  simp [embed, join]

theorem embed_mul (A : Finset (Fin n)) (X Y : Matrix (A → QubitBasis) (A → QubitBasis) ℂ) :
    embed A X * embed A Y = embed A (X * Y) := by
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp (split A).symm, Fintype.sum_prod_type]
  obtain ⟨⟨a, c⟩, rfl⟩ := (split A).symm.surjective x
  obtain ⟨⟨a', c'⟩, rfl⟩ := (split A).symm.surjective y
  simp only [← join.eq_def, embed_join, Matrix.mul_apply]
  by_cases h : c = c'
  · subst h
    rw [Finset.sum_comm, Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero
    intro a'' _
    apply Finset.sum_eq_zero
    intro c'' _
    by_cases h1 : c = c'' <;> by_cases h2 : c'' = c' <;> simp_all

lemma card_out_configs (A : Finset (Fin n)) :
    Fintype.card ({i : Fin n // i ∉ A} → QubitBasis) = 2 ^ (n - A.card) := by
  rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  simp [QubitBasis]

/-- `tr_{Aᶜ} (X ⊗ 1) = 2^{|Aᶜ|} X`. -/
theorem ptrace_embed (A : Finset (Fin n)) (X : Matrix (A → QubitBasis) (A → QubitBasis) ℂ) :
    ptrace A (embed A X) = ((2 : ℂ) ^ (n - A.card)) • X := by
  ext a a'
  simp only [ptrace, embed_join, ite_true, Finset.sum_const, Finset.card_univ, card_out_configs,
    Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem embed_injective (A : Finset (Fin n)) : Function.Injective (embed A) := by
  intro X Y h
  have h2 := congrArg (ptrace A) h
  rw [ptrace_embed, ptrace_embed] at h2
  exact smul_right_injective _ (pow_ne_zero _ two_ne_zero) h2

/-! ## Paulis -/

/-- the matrix of `g` on the qubits of `A` only, with `g`'s phase -/
noncomputable def restrict (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) :
    Matrix (A → QubitBasis) (A → QubitBasis) ℂ :=
  Matrix.of fun a a' =>
    PauliGroupElement.phasePowerToComplex g.phasePower * ∏ i : A, (g.operators i).toMatrix (a i) (a' i)

/-- `g` is the identity on every qubit outside `A` -/
def IdOff (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) : Prop :=
  ∀ i ∉ A, g.operators i = PauliOperator.I

instance (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) : Decidable (IdOff A g) := by
  unfold IdOff; infer_instance

/-- the entries of a Pauli, factored into the qubits of `A` and the qubits outside `A` -/
lemma toMatrix_join (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) (a a' c c') :
    g.toMatrix (join A a c) (join A a' c') =
      restrict A g a a' * ∏ i : {i : Fin n // i ∉ A}, (g.operators i).toMatrix (c i) (c' i) := by
  simp only [NQubitPauliGroupElement.toMatrix, NQubitPauliOperator.toMatrix, Matrix.smul_apply,
    smul_eq_mul, restrict, Matrix.of_apply, mul_assoc]
  congr 1
  set F : Fin n → ℂ := fun i => (g.operators i).toMatrix (join A a c i) (join A a' c' i) with hF
  rw [← Finset.prod_mul_prod_compl A F, ← Finset.prod_coe_sort A F,
    Finset.prod_subtype Aᶜ (fun x => Finset.mem_compl) F]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => by rw [hF]; simp only [join_in])
  · exact Finset.prod_congr rfl (fun i _ => by rw [hF]; simp only [join_out])

lemma trace_pauli (P : PauliOperator) :
    ∑ b : QubitBasis, P.toMatrix b b = if P = PauliOperator.I then 2 else 0 := by
  cases P <;> simp [PauliOperator.toMatrix, Xmat, Ymat, Zmat, Fin.sum_univ_two]

/-- **Lemma (iii): the partial trace of a Pauli.** `tr_{Aᶜ} g` is `2^{n−|A|} · g|_A` when `g` is
    the identity on every qubit outside `A`, and `0` otherwise. -/
theorem ptrace_pauli (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) :
    ptrace A g.toMatrix =
      if IdOff A g then ((2 : ℂ) ^ (n - A.card)) • restrict A g else 0 := by
  ext a a'
  simp only [ptrace, toMatrix_join, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∉ A}) (b : QubitBasis) =>
    (g.operators i).toMatrix b b)]
  simp only [trace_pauli]
  split_ifs with h
  · have hprod : ∏ i : {i : Fin n // i ∉ A},
        (if g.operators i = PauliOperator.I then (2 : ℂ) else 0) = 2 ^ (n - A.card) := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [if_pos (h i i.2)]), Finset.prod_const,
        Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    rw [hprod, Matrix.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨i, hi, hne⟩ : ∃ i, i ∉ A ∧ g.operators i ≠ PauliOperator.I := by
      simp only [IdOff, not_forall] at h
      obtain ⟨i, hi, hne⟩ := h
      exact ⟨i, hi, hne⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simp [hne])]
    simp

/-- A Pauli that is the identity outside `A` is `g|_A ⊗ 1`. -/
theorem toMatrix_eq_embed (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) (hg : IdOff A g) :
    g.toMatrix = embed A (restrict A g) := by
  ext x y
  obtain ⟨⟨a, c⟩, rfl⟩ := (split A).symm.surjective x
  obtain ⟨⟨a', c'⟩, rfl⟩ := (split A).symm.surjective y
  simp only [← join.eq_def, toMatrix_join, embed_join]
  rw [Finset.prod_congr rfl (fun i _ => by rw [hg i i.2, PauliOperator.toMatrix_I,
    Matrix.one_apply])]
  rw [Fintype.prod_boole]
  by_cases h : c = c'
  · subst h; simp
  · have : ¬ ∀ i, c i = c' i := fun h' => h (funext h')
    rw [if_neg this, if_neg h, mul_zero]

lemma idOff_iff (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) :
    IdOff A g ↔ zeroCols A (NQubitPauliOperator.toSymplectic g.operators) = 0 :=
  (zeroCols_toSymplectic_eq_zero A g.operators).symm

lemma zeroCols_mul (A : Finset (Fin n)) (g h : NQubitPauliGroupElement n) :
    zeroCols A (NQubitPauliOperator.toSymplectic (g * h).operators) =
      zeroCols A (NQubitPauliOperator.toSymplectic g.operators) +
        zeroCols A (NQubitPauliOperator.toSymplectic h.operators) := by
  rw [← map_add]
  congr 1
  funext j
  exact toSymplectic_mul g h j

lemma idOff_mul (A : Finset (Fin n)) {g h : NQubitPauliGroupElement n} (hg : IdOff A g)
    (hh : IdOff A h) : IdOff A (g * h) := by
  rw [idOff_iff] at *
  rw [zeroCols_mul, hg, hh, add_zero]

lemma idOff_of_mul (A : Finset (Fin n)) {g h : NQubitPauliGroupElement n} (hg : IdOff A g)
    (hgh : IdOff A (g * h)) : IdOff A h := by
  rw [idOff_iff] at *
  rw [zeroCols_mul, hg, zero_add] at hgh
  exact hgh

/-- Restriction is multiplicative on Paulis that are the identity outside `A`. -/
theorem restrict_mul (A : Finset (Fin n)) {g h : NQubitPauliGroupElement n} (hg : IdOff A g)
    (hh : IdOff A h) : restrict A (g * h) = restrict A g * restrict A h := by
  apply embed_injective A
  rw [← embed_mul, ← toMatrix_eq_embed A _ (idOff_mul A hg hh), ← toMatrix_eq_embed A _ hg,
    ← toMatrix_eq_embed A _ hh, NQubitPauliGroupElement.toMatrix_mul]

end HappyQEC.PartialTrace
