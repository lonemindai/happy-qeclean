/-
  HappyQEC/Boundary.lean — **gap N closed for the 13-tile network**: the 42 boundary
  generators, with their true signs, stabilize the state obtained by contracting the 13 tile
  tensors along the 18 internal edges, and that state is nonzero.

  * `psiH_zero : psiH 0 = -8` — 512 kernel-checked partial sums (`Boundary/Chunks*`), so
    `vecH ≠ 0`: the stabilizer claim is not vacuous.
  * `trueGens` — the parent's 42 boundary Pauli operators with the signs `negFlags`;
    `trueGens_fix`: each one fixes `vecH` (certificates `Boundary/Certs` + `maskOK_fixes`).
  * `happyGroup` — QECLean's `mkStabilizerFromGenerators` on `trueGens`; the `-I` condition is
    *derived* from `vecH ≠ 0`, commutation from the parent's `contracted_commute`.
  * `happy_rt_contracted` (**headline**): `vecH` is nonzero and in QECLean's codespace of
    `happyGroup`, and for every contiguous region the stabilizer entropy of `happyGroup`
    equals the min cut.
-/
import HappyQEC.Boundary.Certs
import HappyQEC.Boundary.Chunks0
import HappyQEC.Boundary.Chunks1
import HappyQEC.Boundary.Chunks2
import HappyQEC.Boundary.Chunks3
import HappyQEC.Boundary.Chunks4
import HappyQEC.Boundary.Chunks5
import HappyQEC.Boundary.Chunks6
import HappyQEC.Boundary.Chunks7
import HappyQEC.Network
import HappyQEC.Signs

namespace HappyQEC.Boundary

open HappyQEC HappyQEC.TN HappyQEC.HappyState HappyQEC.Data HappyQEC.MinCut Quantum Matrix
open Quantum.NQubitPauliGroupElement Quantum.StabilizerGroup

/-! ## The contracted state is nonzero -/

theorem chunks_all : ∀ i < 512,
    ∑ j ∈ Finset.range 512, gW (512 * i + j) = chunkVals.getD i 0 := by
  intro i hi
  by_cases h0 : i < 64
  · exact chunks0 i (by omega) h0
  by_cases h1 : i < 128
  · exact chunks1 i (by omega) h1
  by_cases h2 : i < 192
  · exact chunks2 i (by omega) h2
  by_cases h3 : i < 256
  · exact chunks3 i (by omega) h3
  by_cases h4 : i < 320
  · exact chunks4 i (by omega) h4
  by_cases h5 : i < 384
  · exact chunks5 i (by omega) h5
  by_cases h6 : i < 448
  · exact chunks6 i (by omega) h6
  exact chunks7 i (by omega) hi

/-- **The contracted HaPPY state has amplitude `-8` at the all-zero boundary configuration.** -/
theorem psiH_zero : psiH 0 = -8 := by
  rw [psiH_zero_eq, show (2 : ℕ) ^ 18 = 512 * 512 by norm_num, sum_range_mul,
    Finset.sum_congr rfl (fun i hi => chunks_all i (Finset.mem_range.mp hi))]
  decide +kernel

/-- **The contracted HaPPY state is not the zero vector.** -/
theorem vecH_ne_zero : vecH ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [vecH, psiH_zero] at h0

/-! ## The 42 boundary generators with their true signs -/

/-- the parent's 42 boundary Pauli operators, with sign `-1` exactly where `negFlags` says -/
def trueGens : List (NQubitPauliGroupElement 42) :=
  contractedMasks.mapIdx (fun i m => sgnElem (negFlags.getD i false) m)

lemma length_contractedMasks : contractedMasks.length = 42 := by decide

lemma mem_trueGens {g : NQubitPauliGroupElement 42} (hg : g ∈ trueGens) :
    ∃ i < 42, g = sgnElem (negFlags.getD i false) (contractedMasks.getD i 0) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
  refine ⟨i, by simpa [length_contractedMasks] using hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, hi]

/-- **Each signed generator fixes the contracted state** (QECLean's `IsStabilizedVec`). -/
theorem trueGens_fix : ∀ g ∈ trueGens, IsStabilizedVec g vecH := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := mem_trueGens hg
  exact maskOK_fixes _ _ _ (certs i hi)

theorem closure_fix :
    ∀ g ∈ Subgroup.closure (listToSet trueGens), IsStabilizedVec g vecH := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact trueGens_fix x hx
  | one => exact identity_stabilizes_vec vecH
  | mul x y _ _ hx hy => exact IsStabilizedVec.mul hx hy
  | inv x _ hx => exact IsStabilizedVec.inv hx

/-- Phases do not change whether two Pauli group elements commute. -/
lemma comm_of_phaseZero {n : ℕ} (p q : Fin 4) (o o' : NQubitPauliOperator n)
    (h : (⟨0, o⟩ : NQubitPauliGroupElement n) * ⟨0, o'⟩ = ⟨0, o'⟩ * ⟨0, o⟩) :
    (⟨p, o⟩ : NQubitPauliGroupElement n) * ⟨q, o'⟩ = ⟨q, o'⟩ * ⟨p, o⟩ := by
  have h1 := congrArg NQubitPauliGroupElement.phasePower h
  have h2 := congrArg NQubitPauliGroupElement.operators h
  simp only [mul_eq, mul, zero_add] at h1 h2 ⊢
  rw [h1, h2, add_comm p q]

theorem trueGens_comm : ∀ g ∈ trueGens, ∀ h ∈ trueGens, g * h = h * g := by
  intro g hg h hh
  obtain ⟨i, hi, rfl⟩ := mem_trueGens hg
  obtain ⟨j, hj, rfl⟩ := mem_trueGens hh
  have mi : contractedMasks.getD i 0 ∈ contractedMasks := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show i < contractedMasks.length by rw [length_contractedMasks]; exact hi), Option.getD_some]
    exact List.getElem_mem _
  have mj : contractedMasks.getD j 0 ∈ contractedMasks := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show j < contractedMasks.length by rw [length_contractedMasks]; exact hj), Option.getD_some]
    exact List.getElem_mem _
  have hc := pairwise_commute_of_allCommuteB 42 contractedMasks contracted_commute
    _ (List.mem_map_of_mem mi) _ (List.mem_map_of_mem mj)
  exact comm_of_phaseZero _ _ _ _ hc

lemma toMatrix_minusOne (n : ℕ) :
    (minusOne n).toMatrix = (-1 : ℂ) • (1 : Matrix (NQubitBasis n) (NQubitBasis n) ℂ) := by
  have h1 : (1 : NQubitPauliGroupElement n).toMatrix = 1 := toMatrix_one n
  have e1 : (1 : NQubitPauliGroupElement n).toMatrix =
      PauliGroupElement.phasePowerToComplex 0 • (NQubitPauliOperator.identity n).toMatrix := rfl
  have e2 : (minusOne n).toMatrix =
      PauliGroupElement.phasePowerToComplex 2 • (NQubitPauliOperator.identity n).toMatrix := rfl
  rw [e1, PauliGroupElement.phasePowerToComplex_0, one_smul] at h1
  rw [e2, h1]
  congr 1
  simp [PauliGroupElement.phasePowerToComplex]

/-- **`-I` is not generated**: it would negate the nonzero state `vecH`. -/
theorem trueGens_no_neg : negIdentity 42 ∉ Subgroup.closure (listToSet trueGens) := by
  intro h
  have h1 := closure_fix _ h
  unfold IsStabilizedVec at h1
  rw [negIdentity_eq_minusOne, toMatrix_minusOne, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  apply vecH_ne_zero
  have h2 : (2 : ℂ) • vecH = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The stabilizer group of the contracted HaPPY state**, as a QECLean `StabilizerGroup`. -/
noncomputable def happyGroup : StabilizerGroup 42 :=
  mkStabilizerFromGenerators 42 trueGens trueGens_comm trueGens_no_neg

/-- the contracted state lies in QECLean's codespace of `happyGroup` -/
theorem vecH_mem_codespace : vecH ∈ codespaceSubmodule happyGroup :=
  fun g hg => closure_fix g hg

theorem trueGens_ops : trueGens.map (·.operators) = contractedGens.map (·.operators) := by
  apply List.ext_getElem
  · simp [trueGens, contractedGens]
  · intro k h1 h2
    simp [trueGens, contractedGens, sgnElem, elemOfMask]

/-- `happyGroup` has the parent presentation's entropy on every region. -/
theorem happyGroup_entropy (A : Finset (Fin 42)) :
    stabEntropy happyGroup A = stabEntropy presentation.toCode.toStabilizerGroup A :=
  stabEntropy_boundary_any_phases happyGroup trueGens trueGens_ops rfl A

/-- **Headline (gap N closed for this network).** The state `psiH` obtained by contracting the
    13 HaPPY tile tensors along the 18 internal edges is nonzero and lies in QECLean's codespace
    of `happyGroup`, the group generated by the 42 boundary generators with their true signs;
    and for each of the 1722 contiguous boundary regions, the stabilizer entropy of
    `happyGroup` on the region equals the minimum cut. -/
theorem happy_rt_contracted :
    psiH = contract role Psi ∧ vecH ≠ 0 ∧ vecH ∈ codespaceSubmodule happyGroup ∧
    happyGroup.toSubgroup = Subgroup.closure (listToSet trueGens) ∧
    trueGens.map (·.operators) = contractedGens.map (·.operators) ∧
    (∀ s < 42, ∀ len, 0 < len → len < 42 →
      IsMinCut (interval s len) (stabEntropy happyGroup (regionOf (interval s len)))) :=
  ⟨rfl, vecH_ne_zero, vecH_mem_codespace, rfl, trueGens_ops,
    fun s hs len h0 h42 => by rw [happyGroup_entropy]; exact rt_all_contiguous s hs len h0 h42⟩

end HappyQEC.Boundary
