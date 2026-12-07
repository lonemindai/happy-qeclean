/-
  HappyQEC/Symmetry.lean — a generic entropy theorem for every pure stabilizer state
  (gap 3d, partial; not specific to any network).

  `stabEntropy_compl`: for any QECLean `[[n, 0]]` stabilizer code (a pure stabilizer state)
  and any region `A`, `stabEntropy A = stabEntropy Aᶜ` — the entanglement entropy of a pure
  state is the same on both sides of the cut.

  Proof (linear algebra over 𝔽₂, against QECLean's symplectic form `sympBilinForm`):
  * the symplectic image `V` is Lagrangian: isotropic (QECLean `sympImage_le_sympOrthogonal`)
    and of dimension `n` (QECLean `finrank_sympImage`), so `V^ω = V`;
  * the vectors supported on `A` are the `ω`-orthogonal of those supported on `Aᶜ`;
  * so `V ∩ W_A = (V + W_{Aᶜ})^ω`, and counting dimensions gives
    `|A| − dim(V ∩ W_A) = |Aᶜ| − dim(V ∩ W_{Aᶜ})`.
-/
import HappyQEC.Entropy

namespace HappyQEC

open Quantum Quantum.NQubitPauliOperator Quantum.NQubitPauliGroupElement Module

variable {n : ℕ}

/-- the vectors supported on the qubits of `B` (both their X and Z coordinates) -/
noncomputable def suppSub (B : Finset (Fin n)) : Submodule (ZMod 2) (Fin (n + n) → ZMod 2) :=
  ⨅ c ∈ {c : Fin (n + n) | colQubit c ∉ B},
    LinearMap.ker (LinearMap.proj c : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2)

lemma mem_suppSub (B : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) :
    v ∈ suppSub B ↔ ∀ c, colQubit c ∉ B → v c = 0 := by
  simp [suppSub, Submodule.mem_iInf]

lemma card_colQubit_mem (B : Finset (Fin n)) :
    Fintype.card {c : Fin (n + n) // colQubit c ∈ B} = 2 * B.card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_add]
  simp only [colQubit_castAdd, colQubit_natAdd, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id]
  omega

lemma finrank_suppSub (B : Finset (Fin n)) : finrank (ZMod 2) (suppSub B) = 2 * B.card := by
  classical
  have hd : Disjoint {c : Fin (n + n) | colQubit c ∈ B} {c | colQubit c ∉ B} :=
    Set.disjoint_left.mpr fun c h1 h2 => h2 h1
  have hu : Set.univ ⊆ {c : Fin (n + n) | colQubit c ∈ B} ∪ {c | colQubit c ∉ B} :=
    fun c _ => by by_cases h : colQubit c ∈ B <;> simp [h]
  rw [suppSub, (LinearMap.iInfKerProjEquiv (ZMod 2) (fun _ : Fin (n + n) => ZMod 2) hd hu).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  convert card_colQubit_mem B

/-- the kernel of `zeroCols A` is the space of vectors supported on `A` -/
lemma ker_zeroCols (A : Finset (Fin n)) : LinearMap.ker (zeroCols A) = suppSub A := by
  ext v
  rw [LinearMap.mem_ker, mem_suppSub]
  constructor
  · intro h c hc
    have := congrFun h c
    simpa [zeroCols_apply, hc] using this
  · intro h
    funext c
    rw [zeroCols_apply]
    split_ifs with hc
    · rfl
    · exact h c hc

/-- rank–nullity for `zeroCols A` on a subspace `V`: QECLean's
    `BBBocksteinRank.finrank_map_add_finrank_inf_ker`, applied with `ker (zeroCols A) = suppSub A`. -/
lemma finrank_map_add_inf (V : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)) (A : Finset (Fin n)) :
    finrank (ZMod 2) (V.map (zeroCols A)) + finrank (ZMod 2) (V ⊓ suppSub A : Submodule _ _) =
      finrank (ZMod 2) V := by
  rw [← ker_zeroCols]
  exact Quantum.Stabilizer.Homological.BBBocksteinRank.finrank_map_add_finrank_inf_ker (zeroCols A) V

/-- vectors supported on `A` are `ω`-orthogonal to vectors supported on `Aᶜ` -/
lemma suppSub_le_orth (A : Finset (Fin n)) : suppSub A ≤ sympOrthogonal (suppSub Aᶜ) := by
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  rw [mem_suppSub] at hv hw
  show symplecticBilinear w v = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [hw (Fin.castAdd n i) (by simp [hi]), hw (Fin.natAdd n i) (by rw [colQubit_natAdd]; simpa using hi)]
    ring
  · rw [hv (Fin.castAdd n i) (by simp [hi]), hv (Fin.natAdd n i) (by rw [colQubit_natAdd]; simpa using hi)]
    ring

lemma orth_suppSub_compl (A : Finset (Fin n)) : sympOrthogonal (suppSub Aᶜ) = suppSub A := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (suppSub_le_orth A)
  rw [LinearMap.BilinForm.finrank_orthogonal sympBilinForm_nondegenerate, Module.finrank_fin_fun,
    finrank_suppSub, finrank_suppSub, Finset.card_compl, Fintype.card_fin]
  have := Finset.card_le_univ A
  rw [Fintype.card_fin] at this
  omega

/-- **Lagrangian.** The symplectic image of a pure (`k = 0`) stabilizer code is its own
    symplectic orthogonal. -/
theorem sympImage_lagrangian (C : StabilizerGroup.StabilizerCode n 0) :
    sympOrthogonal C.toStabilizerGroup.sympImage = C.toStabilizerGroup.sympImage := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (StabilizerGroup.sympImage_le_sympOrthogonal _)
  rw [LinearMap.BilinForm.finrank_orthogonal sympBilinForm_nondegenerate, Module.finrank_fin_fun,
    StabilizerGroup.StabilizerCode.finrank_sympImage C]
  omega

/-- **Entropy symmetry for pure stabilizer states.** For any QECLean `[[n, 0]]` stabilizer code
    (a pure stabilizer state) and any region `A`: `S(A) = S(Aᶜ)`. -/
theorem stabEntropy_compl (C : StabilizerGroup.StabilizerCode n 0) (A : Finset (Fin n)) :
    stabEntropy C.toStabilizerGroup A = stabEntropy C.toStabilizerGroup Aᶜ := by
  simp only [stabEntropy, card_regionSet, Nat.log_pow (by norm_num : 1 < 2)]
  have hV : finrank (ZMod 2) C.toStabilizerGroup.sympImage = n := by
    simpa using StabilizerGroup.StabilizerCode.finrank_sympImage C
  have e1 := finrank_map_add_inf C.toStabilizerGroup.sympImage A
  have e2 := finrank_map_add_inf C.toStabilizerGroup.sympImage Aᶜ
  have hinf : C.toStabilizerGroup.sympImage ⊓ suppSub A =
      sympOrthogonal (C.toStabilizerGroup.sympImage ⊔ suppSub Aᶜ) := by
    rw [sympOrthogonal_sup, sympImage_lagrangian C, orth_suppSub_compl]
  have h3 : finrank (ZMod 2) (C.toStabilizerGroup.sympImage ⊓ suppSub A : Submodule _ _) =
      (n + n) - finrank (ZMod 2) (C.toStabilizerGroup.sympImage ⊔ suppSub Aᶜ : Submodule _ _) := by
    rw [hinf, LinearMap.BilinForm.finrank_orthogonal sympBilinForm_nondegenerate,
      Module.finrank_fin_fun]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq C.toStabilizerGroup.sympImage (suppSub Aᶜ)
  have h5 := finrank_suppSub (Aᶜ : Finset (Fin n))
  have hc := Finset.card_compl A
  have hA := Finset.card_le_univ A
  rw [Fintype.card_fin] at hc hA
  have hle : finrank (ZMod 2) (C.toStabilizerGroup.sympImage ⊔ suppSub Aᶜ : Submodule _ _) ≤ n + n := by
    have := Submodule.finrank_le (C.toStabilizerGroup.sympImage ⊔ suppSub Aᶜ)
    rwa [Module.finrank_fin_fun] at this
  omega

/-- Presentation form: for the state presented by any `[[n, 0]]` QECLean presentation. -/
theorem stabEntropy_compl_presentation (P : StabilizerGroup.StabilizerCode.Presentation n 0)
    (A : Finset (Fin n)) :
    stabEntropy P.toCode.toStabilizerGroup A = stabEntropy P.toCode.toStabilizerGroup Aᶜ :=
  stabEntropy_compl P.toCode A

end HappyQEC
