/-
  NegControlPushPass.lean — negative control, proved side.
  Pushing from 4 legs of the tile to the other 2 is FALSE: `Z` on leg 0 (acting inside legs
  {0,1,2,3}) has no equivalent Pauli on legs {4,5}. Reason: the tile stabilizer `XZZXII`
  (generator 0 of HaPPY eq. (A.5)) lies inside legs {0,1,2,3} and anticommutes with `Z₀`,
  so `push_iff_vec` forbids it.
-/
import HappyQEC.TilePush

set_option autoImplicit false

open Quantum Quantum.StabilizerGroup Quantum.NQubitPauliGroupElement Matrix
open HappyQEC HappyQEC.PartialTrace HappyQEC.Pushing HappyQEC.TilePush Quantum.NQubitPauliOperator

namespace NegControlPush

/-- legs {0,1,2,3}: more than half of the six legs -/
def A4 : Finset (Fin 6) := {0, 1, 2, 3}

/-- the tile generator `XZZXII` -/
def g0 : NQubitPauliGroupElement 6 := elemOfMask 6 (9 ||| 6 <<< 6)

theorem g0_mem : g0 ∈ tileGroup.toSubgroup :=
  Subgroup.subset_closure (by simp [listToSet, tileGens, tileMasks, gens513, g0])

theorem g0_region : g0 ∈ regionSet tileGroup A4 :=
  ⟨g0_mem, by decide +kernel⟩

theorem z0_g0_anticommute : ¬ (zAt 0 * g0 = g0 * zAt 0) := by
  rw [commute_iff_symp, toSymplectic_zAt]
  decide +kernel

/-- **`Z₀` cannot be pushed from legs {0,1,2,3} to legs {4,5}**, at the vector level. -/
theorem tile_no_push_4_to_2 :
    ¬ ∃ Q : NQubitPauliGroupElement 6, IdOff A4ᶜ Q ∧
      Q.toMatrix *ᵥ Tile.vecT513 = (zAt 0).toMatrix *ᵥ Tile.vecT513 := by
  rw [push_iff_vec tileGroup card_elems_tileGroup vecT513_mem_codespace
    Tile.T513_is_stabilizer_state.1 A4 (zAt 0) (by decide +kernel)]
  intro h
  exact z0_g0_anticommute (h g0 g0_region)

/-- ... so the 4 → 2 pushing claim fails for the tile. -/
theorem tile_not_all_push_4_to_2 :
    ¬ ∀ P : NQubitPauliGroupElement 6, IdOff A4 P →
      ∃ g ∈ tileGroup.toSubgroup, IdOff A4ᶜ (P * g) := by
  intro h
  obtain ⟨g, hg, hPg⟩ := h (zAt 0) (by decide +kernel)
  exact tile_no_push_4_to_2 ⟨zAt 0 * g, hPg, push_vec tileGroup hg _ vecT513_mem_codespace⟩

/-- `Z₀` times the tile stabilizer with generator coefficients `c`, as a symplectic vector -/
def w (c : Fin 6 → ZMod 2) : Fin (6 + 6) → ZMod 2 :=
  toSymplectic (zAt (0 : Fin 6)).operators +
    (c 0 • tv 0 + c 1 • tv 1 + c 2 • tv 2 + c 3 • tv 3 + c 4 • tv 4 + c 5 • tv 5)

/-- Positive check of the same decision procedure (it is not vacuous): `Z₀` does push from
    legs {0,1,2} to legs {3,4,5} — a 3|3 split, allowed by `tile_push`. -/
theorem push_3_to_3_kernel : ∃ c : Fin 6 → ZMod 2, ∀ i : Fin 6, i.val < 3 →
    w c (Fin.castAdd 6 i) = 0 ∧ w c (Fin.natAdd 6 i) = 0 := by
  decide +kernel

/-- The kernel-evaluated 4 → 2 claim, proved false (negation of `false_push_kernel`). -/
theorem not_push_4_to_2_kernel : ¬ ∃ c : Fin 6 → ZMod 2, ∀ i : Fin 6, i.val < 4 →
    w c (Fin.castAdd 6 i) = 0 ∧ w c (Fin.natAdd 6 i) = 0 := by
  decide +kernel


/-- The kernel-evaluated claim of NegControlPushFail.lean is *exactly* the QECLean-level pushing
    statement for `Z₀` from legs {0,1,2,3} to legs {4,5}: some tile stabilizer `g` makes
    `Z₀ * g` the identity on legs 0-3 iff some combination `c` of the six generators does so
    in the binary symplectic form. -/
theorem kernel_form_iff :
    (∃ g ∈ tileGroup.toSubgroup, IdOff A4ᶜ (zAt 0 * g)) ↔
      ∃ c : Fin 6 → ZMod 2, ∀ i : Fin 6, i.val < 4 →
        w c (Fin.castAdd 6 i) = 0 ∧ w c (Fin.natAdd 6 i) = 0 := by
  have hA4 : ∀ i : Fin 6, i ∈ A4 ↔ i.val < 4 := by decide
  have hw : ∀ (c : Fin 6 → ZMod 2) (g : NQubitPauliGroupElement 6),
      toSymplectic g.operators = c 0 • tv 0 + c 1 • tv 1 + c 2 • tv 2 + c 3 • tv 3 + c 4 • tv 4 +
        c 5 • tv 5 → toSymplectic (zAt 0 * g).operators = w c := by
    intro c g hg
    rw [toSymplectic_mul_ops, hg]; rfl
  constructor
  · rintro ⟨g, hg, hPg⟩
    have hmem : toSymplectic g.operators ∈ tileGroup.sympImage :=
      (mem_sympImage_iff tileGroup _).mpr ⟨g, hg, rfl⟩
    rw [sympImage_tileGroup, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Fin.sum_univ_six] at hc
    refine ⟨c, fun i hi => ?_⟩
    have hs := (idOff_iff_supp _ _).mp hPg
    rw [hw c g hc.symm, mem_supp_iff] at hs
    have hiA : i ∉ A4ᶜ := by simpa [Finset.mem_compl] using (hA4 i).mpr hi
    exact ⟨hs _ (by rw [colQubit_castAdd]; exact hiA), hs _ (by rw [colQubit_natAdd]; exact hiA)⟩
  · rintro ⟨c, hc⟩
    have hspan : c 0 • tv 0 + c 1 • tv 1 + c 2 • tv 2 + c 3 • tv 3 + c 4 • tv 4 + c 5 • tv 5 ∈
        tileGroup.sympImage := by
      rw [sympImage_tileGroup, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, by rw [Fin.sum_univ_six]⟩
    obtain ⟨g, hg, hgv⟩ := (mem_sympImage_iff tileGroup _).mp hspan
    refine ⟨g, hg, (idOff_iff_supp _ _).mpr ?_⟩
    rw [hw c g hgv, mem_supp_iff]
    intro col hcol
    have hin : colQubit col ∈ A4 := by simpa [Finset.mem_compl] using hcol
    have hlt := (hA4 _).mp hin
    induction col using Fin.addCases with
    | left i => rw [colQubit_castAdd] at hlt; exact (hc i hlt).1
    | right i => rw [colQubit_natAdd] at hlt; exact (hc i hlt).2

/-- Hence the kernel's rejection in NegControlPushFail.lean is a rejection of the pushing claim
    itself: `Z₀` has no stabilizer partner `g` with `Z₀ * g` off legs {0,1,2,3}. -/
theorem no_push_4_to_2_via_kernel : ¬ ∃ g ∈ tileGroup.toSubgroup, IdOff A4ᶜ (zAt 0 * g) :=
  kernel_form_iff.not.mpr not_push_4_to_2_kernel

end NegControlPush

-- axioms of the proved negative-control theorems
#print axioms NegControlPush.g0_mem
#print axioms NegControlPush.g0_region
#print axioms NegControlPush.z0_g0_anticommute
#print axioms NegControlPush.tile_no_push_4_to_2
#print axioms NegControlPush.tile_not_all_push_4_to_2
#print axioms NegControlPush.push_3_to_3_kernel
#print axioms NegControlPush.not_push_4_to_2_kernel
#print axioms NegControlPush.kernel_form_iff
#print axioms NegControlPush.no_push_4_to_2_via_kernel
