/-
  HappyQEC/Entropy.lean — the counting theorem behind stabilizer entanglement entropy (gap 3a).

  For a stabilizer group `S` on `n` qubits and a region `A`, let `S_A` be the elements of `S`
  that act as the identity outside `A`. The stabilizer entanglement-entropy formula
  (Fattal–Cubitt–Yamamoto–Bravyi–Chuang 2004) is `S(A) = |A| − log₂ |S_A|` (in bits, for the
  pure state of a full-rank `S`; for the normalized codespace projector in general).

  This file proves the *exact rank fact* that formula reduces to, against QECLean's own
  definitions (`StabilizerGroup.sympImage`, `checkMatrix`, `Presentation.toCode`):

    `|S_A| = 2 ^ (rank(S) − rank(G with the columns of A zeroed))`

  (`card_regionSet`, `card_regionSet_presentation`), and hence, for a `[[n, 0]]` presentation,
  `stabEntropy S A = |A| − (n − rank(G|_{Aᶜ}))` (`stabEntropy_presentation`).

  What is *not* proved here (gap ledger 3a(i)): that `|A| − log₂ |S_A|` is the von Neumann
  entropy of the reduced density matrix `ρ_A` — mathlib has no partial trace / von Neumann
  entropy for this setting. `stabEntropy` is therefore a *definition* (the standard formula),
  and the theorems pin down exactly what it computes.
-/
import HappyQEC.Rank

namespace HappyQEC

open Quantum Quantum.NQubitPauliOperator Quantum.NQubitPauliGroupElement Module

variable {n : ℕ}

/-! ## Columns of the check matrix and the qubits they belong to -/

/-- the qubit that check-matrix column `c` refers to (X columns `0..n-1`, Z columns `n..2n-1`) -/
def colQubit (c : Fin (n + n)) : Fin n :=
  if h : c.val < n then ⟨c.val, h⟩ else ⟨c.val - n, by have := c.isLt; omega⟩

@[simp] lemma colQubit_castAdd (i : Fin n) : colQubit (Fin.castAdd n i) = i := by
  simp [colQubit]

@[simp] lemma colQubit_natAdd (i : Fin n) : colQubit (Fin.natAdd n i) = i := by
  ext; simp [colQubit]

/-- zero the coordinates of every qubit in `A` (keep only the columns of `Aᶜ`) -/
def zeroCols (A : Finset (Fin n)) :
    (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) where
  toFun v c := if colQubit c ∈ A then 0 else v c
  map_add' u v := by funext c; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a v := by funext c; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma zeroCols_apply (A : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) (c : Fin (n + n)) :
    zeroCols A v c = if colQubit c ∈ A then 0 else v c := rfl

/-- An operator's symplectic vector vanishes off `A` iff the operator is the identity off `A`. -/
lemma zeroCols_toSymplectic_eq_zero (A : Finset (Fin n)) (op : NQubitPauliOperator n) :
    zeroCols A (toSymplectic op) = 0 ↔ ∀ i ∉ A, op i = PauliOperator.I := by
  constructor
  · intro h i hi
    apply PauliOperator.toSymplecticSingle_injective
    have h1 := congrFun h (Fin.castAdd n i)
    have h2 := congrFun h (Fin.natAdd n i)
    simp only [zeroCols_apply, colQubit_castAdd, colQubit_natAdd, hi, if_false,
      toSymplectic_X_part, toSymplectic_Z_part, Pi.zero_apply] at h1 h2
    rw [PauliOperator.toSymplecticSingle_I]
    exact Prod.ext h1 h2
  · intro h
    funext c
    rw [zeroCols_apply, Pi.zero_apply]
    split_ifs with hc
    · rfl
    · induction c using Fin.addCases with
      | left i =>
        rw [colQubit_castAdd] at hc
        rw [toSymplectic_X_part, h i hc, PauliOperator.toSymplecticSingle_I]
      | right i =>
        rw [colQubit_natAdd] at hc
        rw [toSymplectic_Z_part, h i hc, PauliOperator.toSymplecticSingle_I]

/-! ## The region subgroup and its size -/

/-- `S_A`: the elements of `S` acting as the identity on every qubit outside `A` -/
def regionSet (S : StabilizerGroup n) (A : Finset (Fin n)) : Set (NQubitPauliGroupElement n) :=
  {g | g ∈ S.toSubgroup ∧ ∀ i ∉ A, g.operators i = PauliOperator.I}

/-- **Counting theorem (gap 3a, the rank fact).** `|S_A| = 2 ^ (dim V − dim (V restricted to
    the columns of Aᶜ))`, where `V` is QECLean's symplectic image of `S`. -/
theorem card_regionSet (S : StabilizerGroup n) (A : Finset (Fin n)) :
    Nat.card (regionSet S A) =
      2 ^ (finrank (ZMod 2) S.sympImage - finrank (ZMod 2) (S.sympImage.map (zeroCols A))) := by
  set V := S.sympImage
  let f := (zeroCols A).domRestrict V
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at hrn
  have hcard : Nat.card (regionSet S A) = Nat.card (LinearMap.ker f) := by
    refine Nat.card_eq_of_bijective
      (fun g => ⟨⟨toSymplectic g.1.operators,
        (StabilizerGroup.mem_sympImage_iff S _).2 ⟨g.1, g.2.1, rfl⟩⟩, ?_⟩) ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact (zeroCols_toSymplectic_eq_zero A _).2 g.2.2
    · intro a b h
      have h' : toSymplectic a.1.operators = toSymplectic b.1.operators :=
        congrArg (fun x : LinearMap.ker f => ((x : V) : Fin (n + n) → ZMod 2)) h
      exact Subtype.ext (StabilizerGroup.toSymplectic_injOn S a.2.1 b.2.1 h')
    · rintro ⟨⟨v, hv⟩, hk⟩
      obtain ⟨g, hg, rfl⟩ := (StabilizerGroup.mem_sympImage_iff S v).1 hv
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hk
      exact ⟨⟨g, hg, (zeroCols_toSymplectic_eq_zero A _).1 hk⟩, rfl⟩
  have hker : Nat.card (LinearMap.ker f) = 2 ^ finrank (ZMod 2) (LinearMap.ker f) :=
    (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker f)).trans
      (by rw [Nat.card_zmod])
  rw [hcard, hker]
  congr 1
  omega

/-! ## Matrix form: the check matrix with the columns of `A` zeroed -/

/-- the matrix `M` with every column belonging to a qubit of `A` set to zero -/
def zeroColsMat {m : Type*} (A : Finset (Fin n)) (M : Matrix m (Fin (n + n)) (ZMod 2)) :
    Matrix m (Fin (n + n)) (ZMod 2) :=
  fun i c => if colQubit c ∈ A then 0 else M i c

lemma finrank_map_sympSpan (L : List (NQubitPauliGroupElement n)) (A : Finset (Fin n)) :
    finrank (ZMod 2) ((sympSpan L).map (zeroCols A)) =
      (zeroColsMat A (checkMatrix L)).rank := by
  rw [Matrix.rank_eq_finrank_span_row, sympSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **Counting theorem, presentation form.** For a QECLean `[[n, k]]` presentation with
    generator list `G`: `|S_A| = 2 ^ ((n − k) − rank(G with the columns of A zeroed))`. -/
theorem card_regionSet_presentation {k : ℕ} (P : StabilizerGroup.StabilizerCode.Presentation n k)
    (A : Finset (Fin n)) :
    Nat.card (regionSet P.toCode.toStabilizerGroup A) =
      2 ^ ((n - k) - (zeroColsMat A (checkMatrix P.generatorsList)).rank) := by
  rw [card_regionSet, StabilizerGroup.StabilizerCode.finrank_sympImage P.toCode]
  rw [P.toCode_toStabilizerGroup, StabilizerGroup.sympImage_mkStabilizerFromGenerators,
    finrank_map_sympSpan]

/-! ## Stabilizer entanglement entropy -/

/-- **Stabilizer entanglement entropy** (in bits) of region `A`: `|A| − log₂ |S_A|`
    (Fattal et al. 2004). A definition; its identification with the von Neumann entropy of
    `ρ_A` is gap-ledger item 3a(i). -/
noncomputable def stabEntropy (S : StabilizerGroup n) (A : Finset (Fin n)) : ℕ :=
  A.card - Nat.log 2 (Nat.card (regionSet S A))

/-- **Entropy = rank formula (pure state).** For a QECLean `[[n, 0]]` presentation (a pure
    stabilizer state) with generator list `G`:
    `stabEntropy A = |A| − (n − rank(G restricted to the columns of Aᶜ))`. -/
theorem stabEntropy_presentation (P : StabilizerGroup.StabilizerCode.Presentation n 0) (A : Finset (Fin n)) :
    stabEntropy P.toCode.toStabilizerGroup A =
      A.card - (n - (zeroColsMat A (checkMatrix P.generatorsList)).rank) := by
  rw [stabEntropy, card_regionSet_presentation, Nat.sub_zero, Nat.log_pow (by norm_num)]

end HappyQEC
