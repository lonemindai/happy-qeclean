/-
  HappyQEC/Pure.lean — the contracted HaPPY state is *the* state of `happyGroup`.

  * `card_elems_happyGroup`: `happyGroup` has `2^42` elements (counting theorem with `A = univ`,
    and the symplectic image of `happyGroup` is that of the parent presentation, dimension 42).
  * `happy_codespace_dim_one`: its QECLean codespace is one-dimensional
    (`finrank_codespace_eq_one`).
  * `happy_state_unique`: every codespace vector is a complex multiple of the contracted state
    `vecH`. So `happyGroup` determines `vecH` up to scale, and the entropy in the RT theorem is
    a property of the contracted state's stabilizer group alone.
-/
import HappyQEC.Boundary
import HappyQEC.Codespace

namespace HappyQEC.Pure

open HappyQEC HappyQEC.Boundary HappyQEC.HappyState Quantum Quantum.StabilizerGroup Module
open Quantum.NQubitPauliGroupElement

attribute [local instance] Classical.decEq
attribute [local instance] Classical.decPred

theorem sympImage_happyGroup :
    happyGroup.sympImage = presentation.toCode.toStabilizerGroup.sympImage := by
  rw [StabilizerGroup.sympImage_eq_span_of_toSubgroup_eq_closure happyGroup _ rfl,
    presentation.toCode_toStabilizerGroup, StabilizerGroup.sympImage_mkStabilizerFromGenerators,
    sympSpan_eq_span_listToSet, image_listToSet_eq_of_operators_eq trueGens _ trueGens_ops]
  rfl

theorem finrank_sympImage_happyGroup : finrank (ZMod 2) happyGroup.sympImage = 42 := by
  rw [sympImage_happyGroup]
  simpa using StabilizerGroup.StabilizerCode.finrank_sympImage presentation.toCode

lemma zeroCols_univ : zeroCols (Finset.univ : Finset (Fin 42)) = 0 := by
  ext v c
  simp [zeroCols]

/-- **`happyGroup` has `2^42` elements.** -/
theorem card_elems_happyGroup : (elems happyGroup).card = 2 ^ 42 := by
  have hset : regionSet happyGroup Finset.univ = ↑(elems happyGroup) := by
    ext g
    simp [regionSet, elems]
  have h := card_regionSet happyGroup Finset.univ
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, zeroCols_univ, Submodule.map_zero,
    finrank_bot, finrank_sympImage_happyGroup] at h
  exact h

/-- **The codespace of `happyGroup` is one-dimensional.** -/
theorem happy_codespace_dim_one : finrank ℂ (codespaceSubmodule happyGroup) = 1 :=
  finrank_codespace_eq_one happyGroup card_elems_happyGroup

/-- **The contracted state spans the codespace.** -/
theorem happy_state_unique :
    ∀ v ∈ codespaceSubmodule happyGroup, ∃ c : ℂ, v = c • vecH := by
  intro v hv
  have hne : (⟨vecH, vecH_mem_codespace⟩ : codespaceSubmodule happyGroup) ≠ 0 := by
    intro h
    exact vecH_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp happy_codespace_dim_one ⟨v, hv⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end HappyQEC.Pure
