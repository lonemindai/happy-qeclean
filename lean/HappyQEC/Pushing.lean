/-
  HappyQEC/Pushing.lean — operator pushing for stabilizer states, and for perfect stabilizer
  tensors.

  Setting: a QECLean stabilizer group `S` on `n` qubits with `|S| = 2^n` (a stabilizer *state*,
  i.e. a tensor with `n` legs), and a set of legs `A`. `regionSet S A` (= `S_A`) is the set of
  elements of `S` that act as the identity on every leg outside `A`.

  * `push_iff_commute` (**pushing, any stabilizer state**). A Pauli `P` acting only on the legs
    of `A` can be multiplied by an element `g ∈ S` so that `P * g` acts only on the legs of
    `Aᶜ` **iff** `P` commutes with every element of `S_A`.
  * `push_vec`: such a `Q = P * g` acts exactly like `P` on every codespace vector.
  * `push_iff_vec`: the same equivalence stated with an arbitrary Pauli `Q` on `Aᶜ` and a
    nonzero codespace vector `ψ`: `∃ Q on Aᶜ, Q ψ = P ψ` iff `P` commutes with `S_A`.
  * `trivial_iff_allPush`, `trivial_iff_stabEntropy`, `trivial_iff_reducedState`: for a region
    `A`, the following are equivalent: `S_A = {1}`; every Pauli on `A` can be pushed to `Aᶜ`;
    `stabEntropy S A = |A|`; the reduced state on `A` is `I / 2^{|A|}` (the state, viewed as a
    map from the legs of `A` to the legs of `Aᶜ`, is proportional to an isometry).
  * **`perfect_push`** (the main statement): for a perfect stabilizer tensor
    (`Family.IsPerfectStab`, the first-round definition: only the identity is supported on
    a region of at most half the legs), every Pauli supported on at most half the legs has an
    equivalent stabilizer-multiplied operator `P * g` supported on the complementary legs.
  * `perfect_iff_reducedState`, `perfect_iff_vnEntropy`: `IsPerfectStab S` is equivalent to
    HaPPY Definition 2 in density-matrix form (every region of at most half the legs has
    reduced state `I / 2^{|A|}`), and to maximal von Neumann entropy `|A| ln 2` there.

  The proofs work in QECLean's binary symplectic space `(ZMod 2)^{2n}` with QECLean's
  nondegenerate form `sympBilinForm`: `S` is its own symplectic complement (it is isotropic of
  dimension `n`), the vectors supported on `A` and those supported on `Aᶜ` are each other's
  complements, and `P` is pushable iff its vector lies in `sympImage S ⊔ V_{Aᶜ}`, whose
  complement is `sympImage S ⊓ V_A` (the vectors of `S_A`).
-/
import HappyQEC.VonNeumann
import HappyQEC.Family

namespace HappyQEC.Pushing

open Quantum Quantum.StabilizerGroup Quantum.NQubitPauliOperator Quantum.NQubitPauliGroupElement
open Matrix Module HappyQEC HappyQEC.PartialTrace HappyQEC.StabProjector HappyQEC.VonNeumann
open HappyQEC.Spectral

set_option autoImplicit false

variable {n : ℕ}

/-! ## Vectors supported on a set of legs -/

/-- `V_A`: symplectic vectors that vanish on every column of a qubit outside `A` -/
abbrev supp (A : Finset (Fin n)) : Submodule (ZMod 2) (Fin (n + n) → ZMod 2) :=
  LinearMap.ker (zeroCols A)

lemma mem_supp_iff (A : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) :
    v ∈ supp A ↔ ∀ c, colQubit c ∉ A → v c = 0 := by
  simp only [supp, LinearMap.mem_ker]
  constructor
  · intro h c hc
    have := congrFun h c
    rwa [zeroCols_apply, if_neg hc] at this
  · intro h
    funext c
    rw [zeroCols_apply, Pi.zero_apply]
    split_ifs with hc
    · rfl
    · exact h c hc

/-- an operator is the identity outside `A` iff its vector is supported on `A` -/
lemma idOff_iff_supp (A : Finset (Fin n)) (g : NQubitPauliGroupElement n) :
    IdOff A g ↔ toSymplectic g.operators ∈ supp A := by
  rw [supp, LinearMap.mem_ker, zeroCols_toSymplectic_eq_zero]
  rfl

lemma symplecticBilinear_supp_compl {A : Finset (Fin n)} {v w : Fin (n + n) → ZMod 2}
    (hv : v ∈ supp A) (hw : w ∈ supp Aᶜ) : symplecticBilinear v w = 0 := by
  rw [mem_supp_iff] at hv hw
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ A
  · have h1 := hw (Fin.castAdd n i) (by rw [colQubit_castAdd]; simpa using hi)
    have h2 := hw (Fin.natAdd n i) (by rw [colQubit_natAdd]; simpa using hi)
    rw [h1, h2]; ring
  · have h1 := hv (Fin.castAdd n i) (by rw [colQubit_castAdd]; exact hi)
    have h2 := hv (Fin.natAdd n i) (by rw [colQubit_natAdd]; exact hi)
    rw [h1, h2]; ring

lemma single_mem_supp {A : Finset (Fin n)} {c : Fin (n + n)} (hc : colQubit c ∈ A) :
    (Pi.single c 1 : Fin (n + n) → ZMod 2) ∈ supp A := by
  rw [mem_supp_iff]
  intro c' hc'
  have : c' ≠ c := fun h => hc' (h ▸ hc)
  simp [this]

/-- **The complement of `V_A` is `V_{Aᶜ}`.** -/
theorem sympOrthogonal_supp (A : Finset (Fin n)) : sympOrthogonal (supp A) = supp Aᶜ := by
  ext v
  constructor
  · intro hv
    rw [mem_supp_iff]
    intro c hc
    have hcA : colQubit c ∈ A := by simpa using hc
    induction c using Fin.addCases with
    | left i =>
      rw [colQubit_castAdd] at hcA
      have h := hv (Pi.single (Fin.natAdd n i) 1) (single_mem_supp (by rw [colQubit_natAdd]; exact hcA))
      have h' : symplecticBilinear (Pi.single (Fin.natAdd n i) 1) v = 0 := h
      rwa [symplecticBilinear_comm, symplecticBilinear_single_natAdd] at h'
    | right i =>
      rw [colQubit_natAdd] at hcA
      have h := hv (Pi.single (Fin.castAdd n i) 1) (single_mem_supp (by rw [colQubit_castAdd]; exact hcA))
      have h' : symplecticBilinear (Pi.single (Fin.castAdd n i) 1) v = 0 := h
      rwa [symplecticBilinear_comm, symplecticBilinear_single_castAdd] at h'
  · intro hv w hw
    show symplecticBilinear w v = 0
    exact symplecticBilinear_supp_compl hw hv

/-- double complement, for QECLean's nondegenerate reflexive form -/
lemma sympOrthogonal_sympOrthogonal (W : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)) :
    sympOrthogonal (sympOrthogonal W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal sympBilinForm_nondegenerate sympBilinForm_isRefl W

/-! ## A full stabilizer group is its own symplectic complement -/

lemma zeroCols_univ' : zeroCols (Finset.univ : Finset (Fin n)) = 0 := by
  ext v c
  simp [zeroCols]

/-- `|S| = 2 ^ dim (sympImage S)`, in the `elems` form used in the first round -/
lemma card_elems_eq (S : StabilizerGroup n) :
    (elems S).card = 2 ^ finrank (ZMod 2) S.sympImage := by
  have hset : regionSet S Finset.univ = ↑(elems S) := by
    ext g
    simp [regionSet, elems]
  have h := card_regionSet S Finset.univ
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, zeroCols_univ', Submodule.map_zero,
    finrank_bot, Nat.sub_zero] at h
  exact h

lemma finrank_sympImage_of_card (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n) :
    finrank (ZMod 2) S.sympImage = n := by
  rw [card_elems_eq] at hS
  exact Nat.pow_right_injective (le_refl 2) hS

/-- **A full stabilizer group is Lagrangian**: `S^⊥ = S` in the binary symplectic space. -/
theorem sympOrthogonal_sympImage (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n) :
    sympOrthogonal S.sympImage = S.sympImage := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (sympImage_le_sympOrthogonal S)
  rw [LinearMap.BilinForm.finrank_orthogonal sympBilinForm_nondegenerate,
    finrank_sympImage_of_card S hS, Module.finrank_fin_fun]
  omega

/-! ## Pushing for any stabilizer state -/

lemma commute_iff_symp (p q : NQubitPauliGroupElement n) :
    p * q = q * p ↔ symplecticBilinear (toSymplectic p.operators) (toSymplectic q.operators) = 0 :=
  (symplecticBilinear_toSymplectic_eq_zero_iff p q).symm

lemma toSymplectic_mul_ops (p q : NQubitPauliGroupElement n) :
    toSymplectic (p * q).operators = toSymplectic p.operators + toSymplectic q.operators := by
  funext j; exact toSymplectic_mul p q j

/-- **Operator pushing through any stabilizer state.** For `|S| = 2^n`, a Pauli `P` that acts
    only on the legs of `A` can be multiplied by a stabilizer `g ∈ S` so that `P * g` acts only
    on the legs of `Aᶜ`, if and only if `P` commutes with every element of `S_A`. -/
theorem push_iff_commute (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    (A : Finset (Fin n)) (P : NQubitPauliGroupElement n) (hP : IdOff A P) :
    (∃ g ∈ S.toSubgroup, IdOff Aᶜ (P * g)) ↔ ∀ h ∈ regionSet S A, P * h = h * P := by
  constructor
  · rintro ⟨g, hg, hPg⟩ h ⟨hh, hhA⟩
    rw [commute_iff_symp]
    have hPg' := (idOff_iff_supp _ _).mp hPg
    have hh' : toSymplectic h.operators ∈ supp A := (idOff_iff_supp A h).mp hhA
    have e1 : symplecticBilinear (toSymplectic (P * g).operators) (toSymplectic h.operators) = 0 := by
      rw [symplecticBilinear_comm]; exact symplecticBilinear_supp_compl hh' hPg'
    have e2 : symplecticBilinear (toSymplectic g.operators) (toSymplectic h.operators) = 0 :=
      (commute_iff_symp g h).mp (S.is_abelian g h hg hh)
    rw [toSymplectic_mul_ops, symplecticBilinear_add_left, e2, add_zero] at e1
    exact e1
  · intro hcomm
    set p := toSymplectic P.operators
    -- `p` is orthogonal to `sympImage S ⊓ V_A`
    have hperp : p ∈ sympOrthogonal (S.sympImage ⊓ supp A) := by
      intro w hw
      obtain ⟨hwS, hwA⟩ := Submodule.mem_inf.mp hw
      obtain ⟨h, hh, rfl⟩ := (mem_sympImage_iff S w).mp hwS
      have hhA : IdOff A h := (idOff_iff_supp A h).mpr hwA
      show symplecticBilinear (toSymplectic h.operators) p = 0
      rw [symplecticBilinear_comm]
      exact (commute_iff_symp P h).mp (hcomm h ⟨hh, hhA⟩)
    -- `sympImage S ⊓ V_A` is the complement of `sympImage S ⊔ V_{Aᶜ}`
    have hsup : sympOrthogonal (S.sympImage ⊔ supp Aᶜ) = S.sympImage ⊓ supp A := by
      rw [sympOrthogonal_sup, sympOrthogonal_sympImage S hS, sympOrthogonal_supp, compl_compl]
    rw [← hsup, sympOrthogonal_sympOrthogonal] at hperp
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hperp
    obtain ⟨g, hg, hgw⟩ := (mem_sympImage_iff S w).mp hw
    refine ⟨g, hg, (idOff_iff_supp _ _).mpr ?_⟩
    have : toSymplectic (P * g).operators = u := by
      rw [toSymplectic_mul_ops, hgw]
      change p + w = u
      have hww : w + w = 0 := funext fun j => CharTwo.add_self_eq_zero (w j)
      rw [← hwu, add_comm w u, add_assoc, hww, add_zero]
    rw [this]; exact hu

/-- The pushed operator `P * g` acts on every codespace vector exactly as `P` does. -/
theorem push_vec (S : StabilizerGroup n) {g : NQubitPauliGroupElement n} (hg : g ∈ S.toSubgroup)
    (P : NQubitPauliGroupElement n) {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) :
    (P * g).toMatrix *ᵥ ψ = P.toMatrix *ᵥ ψ := by
  rw [toMatrix_mul, ← mulVec_mulVec, hψ g hg]

/-- Pauli group elements supported on complementary sets of legs commute. -/
lemma commute_of_supp_compl {A : Finset (Fin n)} {g h : NQubitPauliGroupElement n}
    (hg : IdOff A g) (hh : IdOff Aᶜ h) : g * h = h * g := by
  rw [commute_iff_symp]
  exact symplecticBilinear_supp_compl ((idOff_iff_supp _ _).mp hg) ((idOff_iff_supp _ _).mp hh)

/-- **Pushing, vector form, both directions.** For `|S| = 2^n` and a nonzero codespace vector
    `ψ` (the stabilizer state), a Pauli `P` on the legs of `A` has a Pauli `Q` on the legs of
    `Aᶜ` with `Q ψ = P ψ` iff `P` commutes with every element of `S_A`; and `Q` can then be
    taken of the form `P * g` with `g ∈ S`. -/
theorem push_iff_vec (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0)
    (A : Finset (Fin n)) (P : NQubitPauliGroupElement n) (hP : IdOff A P) :
    (∃ Q : NQubitPauliGroupElement n, IdOff Aᶜ Q ∧ Q.toMatrix *ᵥ ψ = P.toMatrix *ᵥ ψ) ↔
      ∀ h ∈ regionSet S A, P * h = h * P := by
  constructor
  · rintro ⟨Q, hQ, hQψ⟩ h ⟨hh, hhA⟩
    rcases commute_or_anticommute P h with hc | hc
    · exact hc
    · exfalso
      have hQh : h * Q = Q * h := commute_of_supp_compl hhA hQ
      -- `h (P ψ) = P ψ` (through `Q`), and `h (P ψ) = - P ψ` (anticommutation)
      have e1 : h.toMatrix *ᵥ (P.toMatrix *ᵥ ψ) = P.toMatrix *ᵥ ψ := by
        rw [← hQψ, mulVec_mulVec, ← toMatrix_mul, hQh, toMatrix_mul, ← mulVec_mulVec, hψ h hh]
      have e2 : h.toMatrix *ᵥ (P.toMatrix *ᵥ ψ) = -(P.toMatrix *ᵥ ψ) := by
        rw [mulVec_mulVec, ← toMatrix_mul, Anticommute.toMatrix_neg h P (anticommute_symm _ _ hc),
          toMatrix_mul, smul_mulVec, ← mulVec_mulVec, hψ h hh]
        simp
      have hz : P.toMatrix *ᵥ ψ = 0 := by
        have : P.toMatrix *ᵥ ψ = -(P.toMatrix *ᵥ ψ) := e1.symm.trans e2
        have h2 : (2 : ℂ) • (P.toMatrix *ᵥ ψ) = 0 := by
          rw [two_smul]; nth_rewrite 1 [this]; simp
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      apply h0
      have hinv : (P⁻¹).toMatrix * P.toMatrix = 1 := by
        rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]
      rw [← one_mulVec ψ, ← hinv, ← mulVec_mulVec, hz, mulVec_zero]
  · intro hc
    obtain ⟨g, hg, hPg⟩ := (push_iff_commute S hS A P hP).mpr hc
    exact ⟨P * g, hPg, push_vec S hg P hψ⟩

/-! ## When every Pauli on `A` can be pushed -/

/-- `Z` on qubit `i`, identity elsewhere -/
def zAt (i : Fin n) : NQubitPauliGroupElement n :=
  ⟨0, fun j => if j = i then PauliOperator.Z else PauliOperator.I⟩

/-- `X` on qubit `i`, identity elsewhere -/
def xAt (i : Fin n) : NQubitPauliGroupElement n :=
  ⟨0, fun j => if j = i then PauliOperator.X else PauliOperator.I⟩

lemma toSymplectic_zAt (i : Fin n) :
    toSymplectic (zAt i).operators = Pi.single (Fin.natAdd n i) 1 := by
  funext c
  induction c using Fin.addCases with
  | left j =>
    rw [toSymplectic_X_part]
    have : (Fin.castAdd n j : Fin (n + n)) ≠ Fin.natAdd n i := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [Pi.single_eq_of_ne this]
    simp only [zAt]; split_ifs <;> simp
  | right j =>
    rw [toSymplectic_Z_part]
    simp only [zAt]
    by_cases hj : j = i
    · subst hj; simp
    · have : (Fin.natAdd n j : Fin (n + n)) ≠ Fin.natAdd n i := fun h =>
        hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      rw [Pi.single_eq_of_ne this]; simp [hj]

lemma toSymplectic_xAt (i : Fin n) :
    toSymplectic (xAt i).operators = Pi.single (Fin.castAdd n i) 1 := by
  funext c
  induction c using Fin.addCases with
  | left j =>
    rw [toSymplectic_X_part]
    simp only [xAt]
    by_cases hj : j = i
    · subst hj; simp
    · have : (Fin.castAdd n j : Fin (n + n)) ≠ Fin.castAdd n i := fun h =>
        hj (Fin.castAdd_inj.mp h)
      rw [Pi.single_eq_of_ne this]; simp [hj]
  | right j =>
    rw [toSymplectic_Z_part]
    have : (Fin.natAdd n j : Fin (n + n)) ≠ Fin.castAdd n i := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [Pi.single_eq_of_ne this]
    simp only [xAt]; split_ifs <;> simp

lemma idOff_zAt {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) : IdOff A (zAt i) := by
  intro j hj
  have : j ≠ i := fun h => hj (h ▸ hi)
  simp [zAt, this]

lemma idOff_xAt {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) : IdOff A (xAt i) := by
  intro j hj
  have : j ≠ i := fun h => hj (h ▸ hi)
  simp [xAt, this]

/-- An element of `S` whose symplectic vector is zero is the identity. -/
lemma eq_one_of_toSymplectic_zero (S : StabilizerGroup n) {h : NQubitPauliGroupElement n}
    (hh : h ∈ S.toSubgroup) (h0 : toSymplectic h.operators = 0) : h = 1 := by
  apply toSymplectic_injOn S hh S.toSubgroup.one_mem
  simp only
  rw [h0, toSymplectic_one_operators]

/-- **All Paulis on `A` push iff `S_A` is trivial.** -/
theorem trivial_iff_allPush (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    (A : Finset (Fin n)) :
    (∀ g ∈ regionSet S A, g = 1) ↔
      ∀ P : NQubitPauliGroupElement n, IdOff A P → ∃ g ∈ S.toSubgroup, IdOff Aᶜ (P * g) := by
  constructor
  · intro ht P hP
    refine (push_iff_commute S hS A P hP).mpr fun h hh => ?_
    rw [ht h hh, mul_one, one_mul]
  · intro hall h ⟨hh, hhA⟩
    apply eq_one_of_toSymplectic_zero S hh
    have hcomm : ∀ P : NQubitPauliGroupElement n, IdOff A P → P * h = h * P := fun P hP =>
      (push_iff_commute S hS A P hP).mp (hall P hP) h ⟨hh, hhA⟩
    have hsupp := (idOff_iff_supp A h).mp hhA
    rw [mem_supp_iff] at hsupp
    funext c
    by_cases hc : colQubit c ∈ A
    · induction c using Fin.addCases with
      | left i =>
        rw [colQubit_castAdd] at hc
        have e := (commute_iff_symp _ _).mp (hcomm (zAt i) (idOff_zAt hc))
        rw [toSymplectic_zAt, symplecticBilinear_comm, symplecticBilinear_single_natAdd] at e
        exact e
      | right i =>
        rw [colQubit_natAdd] at hc
        have e := (commute_iff_symp _ _).mp (hcomm (xAt i) (idOff_xAt hc))
        rw [toSymplectic_xAt, symplecticBilinear_comm, symplecticBilinear_single_castAdd] at e
        exact e
    · exact hsupp c hc

lemma regionSet_one_mem (S : StabilizerGroup n) (A : Finset (Fin n)) : 1 ∈ regionSet S A :=
  ⟨S.toSubgroup.one_mem, fun _ _ => rfl⟩

lemma trivial_of_card_le_one (S : StabilizerGroup n) (A : Finset (Fin n))
    (h : Nat.card (regionSet S A) ≤ 1) : ∀ g ∈ regionSet S A, g = 1 := by
  intro g hg
  have hsub : Subsingleton (regionSet S A) := (Finite.card_le_one_iff_subsingleton).mp h
  exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : regionSet S A) ⟨1, regionSet_one_mem S A⟩)

lemma card_eq_one_of_trivial (S : StabilizerGroup n) (A : Finset (Fin n))
    (ht : ∀ g ∈ regionSet S A, g = 1) : Nat.card (regionSet S A) = 1 := by
  have hset : regionSet S A = {1} := by
    ext g
    exact ⟨fun hg => ht g hg, by rintro rfl; exact regionSet_one_mem S A⟩
  rw [hset, Nat.card_unique]

/-- **`S_A` is trivial iff the stabilizer entropy of `A` is maximal (`|A|` bits).** -/
theorem trivial_iff_stabEntropy (S : StabilizerGroup n) (A : Finset (Fin n)) :
    (∀ g ∈ regionSet S A, g = 1) ↔ stabEntropy S A = A.card := by
  constructor
  · intro ht
    rw [stabEntropy, card_eq_one_of_trivial S A ht, Nat.log_one_right, Nat.sub_zero]
  · intro he
    rcases Nat.eq_zero_or_pos A.card with hA | hA
    · -- `A = ∅`: an element of `S_∅` is the identity on every qubit
      rw [Finset.card_eq_zero] at hA
      subst hA
      intro g ⟨hg, hgA⟩
      apply eq_one_of_toSymplectic_zero S hg
      have := (idOff_iff_supp (∅ : Finset (Fin n)) g).mp hgA
      rw [mem_supp_iff] at this
      funext c; exact this c (Finset.notMem_empty _)
    · apply trivial_of_card_le_one
      rw [stabEntropy] at he
      have hlog : Nat.log 2 (Nat.card (regionSet S A)) = 0 := by omega
      rcases Nat.log_eq_zero_iff.mp hlog with h | h
      · omega
      · omega

lemma regionElems_eq_singleton (S : StabilizerGroup n) (A : Finset (Fin n))
    (ht : ∀ g ∈ regionSet S A, g = 1) : regionElems S A = {1} := by
  ext g
  simp only [regionElems, elems, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hg, hgA⟩; exact ht g ⟨hg, hgA⟩
  · rintro rfl; exact ⟨S.toSubgroup.one_mem, fun _ _ => rfl⟩

lemma restrict_one (A : Finset (Fin n)) :
    restrict A (1 : NQubitPauliGroupElement n) = 1 := by
  have h1 := toMatrix_eq_embed A (1 : NQubitPauliGroupElement n) (fun _ _ => rfl)
  rw [toMatrix_one] at h1
  have h2 : embed A (1 : Matrix (A → QubitBasis) (A → QubitBasis) ℂ) = 1 := by
    ext x y
    obtain ⟨⟨a, c⟩, rfl⟩ := (split A).symm.surjective x
    obtain ⟨⟨a', c'⟩, rfl⟩ := (split A).symm.surjective y
    simp only [← join.eq_def, embed_join, Matrix.one_apply]
    by_cases hc : c = c'
    · by_cases ha : a = a'
      · subst hc; subst ha; simp
      · have : join A a c ≠ join A a' c' := fun h => ha (by
          have := congrArg (fun z => ((split A) z).1) h
          simpa [join] using this)
        simp [hc, ha]
    · have : join A a c ≠ join A a' c' := fun h => hc (by
        have := congrArg (fun z => ((split A) z).2) h
        simpa [join] using this)
      simp [hc, this]
  exact embed_injective A (h1.symm.trans h2.symm)

/-- the reduced state of a stabilizer state, as a sum over `S_A` -/
lemma reducedState_eq (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) (A : Finset (Fin n)) :
    reducedState A ψ = ((2 : ℂ) ^ A.card)⁻¹ • ∑ g ∈ regionElems S A, restrict A g := by
  rw [reducedState, pureDensity_eq_stabilizerSum S hS hψ h0, ptrace_stabProj]

/-- **`S_A` is trivial iff the reduced state on `A` is maximally mixed**, `ρ_A = I / 2^{|A|}`:
    the state, as a map from the legs of `A` to the legs of `Aᶜ`, is proportional to an
    isometry (HaPPY Definition 1 / eq. (2.2) in density-matrix form). -/
theorem trivial_iff_reducedState (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) (A : Finset (Fin n)) :
    (∀ g ∈ regionSet S A, g = 1) ↔ reducedState A ψ = ((2 : ℂ) ^ A.card)⁻¹ • 1 := by
  rw [reducedState_eq S hS hψ h0]
  have h2A : ((2 : ℂ) ^ A.card)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  constructor
  · intro ht
    rw [regionElems_eq_singleton S A ht, Finset.sum_singleton, restrict_one]
  · intro hρ
    have hsum : ∑ g ∈ regionElems S A, restrict A g = 1 := smul_right_injective _ h2A hρ
    have hsq := regionSum_sq S A
    rw [hsum, Matrix.one_mul] at hsq
    have hc : ((regionElems S A).card : ℂ) = 1 := by
      by_contra hne
      have h' : ((1 : ℂ) - ((regionElems S A).card : ℂ)) • (1 : Matrix (A → QubitBasis)
          (A → QubitBasis) ℂ) = 0 := by
        rw [sub_smul, one_smul, ← hsq, sub_self]
      rcases smul_eq_zero.mp h' with h'' | h''
      · exact hne (sub_eq_zero.mp h'').symm
      · exact one_ne_zero h''
    have hc' : (regionElems S A).card = 1 := by exact_mod_cast hc
    apply trivial_of_card_le_one
    rw [← card_regionElems, hc']

/-! ## Perfect stabilizer tensors -/

open HappyQEC.Family

/-- **Operator pushing through a perfect stabilizer tensor (the main statement).** Let `S`
    (with `|S| = 2^n`) be the stabilizer group of a perfect stabilizer tensor on `n` legs. For
    every set `A` of at most half the legs and every Pauli `P` supported on `A`, there is a
    stabilizer `g ∈ S` such that the stabilizer-multiplied operator `P * g` is supported on the
    complementary legs `Aᶜ` and acts exactly as `P` on the tensor (every codespace vector). -/
theorem perfect_push (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    (hperf : IsPerfectStab S) (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    (P : NQubitPauliGroupElement n) (hP : IdOff A P) :
    ∃ g ∈ S.toSubgroup, IdOff Aᶜ (P * g) ∧
      ∀ ψ ∈ codespaceSubmodule S, (P * g).toMatrix *ᵥ ψ = P.toMatrix *ᵥ ψ := by
  obtain ⟨g, hg, hPg⟩ := (trivial_iff_allPush S hS A).mp (hperf A hA) P hP
  exact ⟨g, hg, hPg, fun ψ hψ => push_vec S hg P hψ⟩

/-- For a perfect tensor and an even split (`2|A| = n`) the pushing stabilizer is unique
    (HaPPY: the tensor is a unitary from `A` to `Aᶜ`). -/
theorem perfect_push_unique (S : StabilizerGroup n) (hperf : IsPerfectStab S)
    (A : Finset (Fin n)) (hA : 2 * A.card = n) (P : NQubitPauliGroupElement n)
    {g g' : NQubitPauliGroupElement n} (hg : g ∈ S.toSubgroup) (hg' : g' ∈ S.toSubgroup)
    (h1 : IdOff Aᶜ (P * g)) (h2 : IdOff Aᶜ (P * g')) : g = g' := by
  have hAc : 2 * Aᶜ.card ≤ n := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hmem : g⁻¹ * g' ∈ regionSet S Aᶜ := by
    refine ⟨S.toSubgroup.mul_mem (S.toSubgroup.inv_mem hg) hg', (idOff_iff_supp _ _).mpr ?_⟩
    have e : toSymplectic (g⁻¹ * g').operators =
        toSymplectic (P * g).operators + toSymplectic (P * g').operators := by
      rw [toSymplectic_mul_ops, toSymplectic_inv_operators, toSymplectic_mul_ops,
        toSymplectic_mul_ops]
      funext j; simp only [Pi.add_apply]
      have hpp : toSymplectic P.operators j + toSymplectic P.operators j = 0 :=
        CharTwo.add_self_eq_zero _
      calc toSymplectic g.operators j + toSymplectic g'.operators j
          = (toSymplectic P.operators j + toSymplectic P.operators j) +
              (toSymplectic g.operators j + toSymplectic g'.operators j) := by rw [hpp, zero_add]
        _ = _ := by ring
    rw [e]
    exact Submodule.add_mem _ ((idOff_iff_supp _ _).mp h1) ((idOff_iff_supp _ _).mp h2)
  have := hperf Aᶜ hAc _ hmem
  rw [inv_mul_eq_one] at this
  exact this

/-- **Converse of pushing** (HaPPY §2, after eq. (2.3)): if every Pauli on every set of at most
    half the legs can be pushed to the complement, the stabilizer tensor is perfect. -/
theorem perfect_iff_allPush (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n) :
    IsPerfectStab S ↔ ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∀ P : NQubitPauliGroupElement n, IdOff A P → ∃ g ∈ S.toSubgroup, IdOff Aᶜ (P * g) :=
  forall_congr' fun A => forall_congr' fun _ => trivial_iff_allPush S hS A

/-- **Perfectness in density-matrix form (HaPPY Definition 2).** For a stabilizer state `ψ`,
    `IsPerfectStab S` iff the reduced state of every region of at most half the legs is
    `I / 2^{|A|}`, i.e. the tensor is proportional to an isometry from `A` to `Aᶜ`. -/
theorem perfect_iff_reducedState (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) :
    IsPerfectStab S ↔ ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      reducedState A ψ = ((2 : ℂ) ^ A.card)⁻¹ • 1 :=
  forall_congr' fun A => forall_congr' fun _ => trivial_iff_reducedState S hS hψ h0 A

/-- **Perfectness as maximal entanglement**: `IsPerfectStab S` iff every region of at most half
    the legs has von Neumann entropy `|A| ln 2`. -/
theorem perfect_iff_vnEntropy (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    {ψ : NQubitVec n} (hψ : ψ ∈ codespaceSubmodule S) (h0 : ψ ≠ 0) :
    IsPerfectStab S ↔ ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      vnEntropy (reducedState_isHermitian A ψ) = (A.card : ℝ) * Real.log 2 := by
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  rw [vnEntropy_reducedState S hS hψ h0 A, trivial_iff_stabEntropy]
  have hl : Real.log 2 ≠ 0 := by positivity
  constructor
  · intro h; rw [h]
  · intro h
    have := mul_right_cancel₀ hl h
    exact_mod_cast this

end HappyQEC.Pushing
