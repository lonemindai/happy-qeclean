/-
  HappyQEC/NetPush.lean — network-level consequences of operator pushing on the 13-tile HaPPY
  holographic state.

  The network is the parent's: 13 six-leg [[5,1,3]] tiles of the {6,4} hexagon tiling (one
  layer), contracted along 18 internal edges, leaving 42 boundary legs. It is a *holographic
  state* (HaPPY Definition 3): it has no bulk (logical) legs, its stabilizer group
  `happyGroup` has `2^42` elements and its codespace is one-dimensional (`Pure`). HaPPY's
  Theorem 1 (the network is an isometry from bulk legs to boundary legs) is about holographic
  *codes* and has no content here. What holds for the state, and is proved here:

  * `net_push_iff` (**every one of the 2^42 boundary regions**): a Pauli `P` on boundary region
    `A` has a Pauli `Q` on the complementary boundary legs with `Q ψ_H = P ψ_H` iff `P`
    commutes with every stabilizer of `ψ_H` supported inside `A`; `Q = P * g`, `g ∈ happyGroup`.
  * `net_allPush_iff_mincut` (**each of the 1722 contiguous regions**): every Pauli on `A`
    can be pushed to `Aᶜ` iff the minimum cut of `A` equals `|A|`.
  * `net_isometry_iff_mincut`: the same condition is equivalent to `ρ_A = I / 2^{|A|}`, i.e. to
    `ψ_H`, as a map from the legs of `A` to the legs of `Aᶜ`, being proportional to an isometry.
  * `net_isometric_count`: exactly 210 of the 1722 contiguous regions have that property;
    `net_short_regions` (all 126 regions of at most 3 legs do) and `net_long_regions` (no
    region of 8 or more legs does).
-/
import HappyQEC.Pushing
import HappyQEC.HappyVN
import HappyQEC.RTAll

set_option autoImplicit false

namespace HappyQEC.NetPush

open Quantum Quantum.StabilizerGroup Quantum.NQubitPauliGroupElement Matrix
open HappyQEC HappyQEC.PartialTrace HappyQEC.Pushing HappyQEC.VonNeumann HappyQEC.MinCut
open HappyQEC.Boundary HappyQEC.HappyState HappyQEC.HappyVN

/-- the contiguous boundary region of `len` legs starting at leg `s` -/
abbrev R (s len : ℕ) : Finset (Fin 42) := regionOf (interval s len)

/-- "every Pauli on `A` has an equivalent Pauli on `Aᶜ` on the HaPPY state" -/
def AllPush (A : Finset (Fin 42)) : Prop :=
  ∀ P : NQubitPauliGroupElement 42, IdOff A P →
    ∃ Q : NQubitPauliGroupElement 42, IdOff Aᶜ Q ∧ Q.toMatrix *ᵥ vecH = P.toMatrix *ᵥ vecH

/-- **Network pushing, any boundary region.** -/
theorem net_push_iff (A : Finset (Fin 42)) (P : NQubitPauliGroupElement 42) (hP : IdOff A P) :
    (∃ Q : NQubitPauliGroupElement 42, IdOff Aᶜ Q ∧ Q.toMatrix *ᵥ vecH = P.toMatrix *ᵥ vecH) ↔
      ∀ h ∈ regionSet happyGroup A, P * h = h * P :=
  push_iff_vec happyGroup Pure.card_elems_happyGroup vecH_mem_codespace vecH_ne_zero A P hP

/-- The pushed operator can always be taken to be `P` times a network stabilizer. -/
theorem net_push_stab (A : Finset (Fin 42)) (P : NQubitPauliGroupElement 42) (hP : IdOff A P)
    (hc : ∀ h ∈ regionSet happyGroup A, P * h = h * P) :
    ∃ g ∈ happyGroup.toSubgroup, IdOff Aᶜ (P * g) ∧
      (P * g).toMatrix *ᵥ vecH = P.toMatrix *ᵥ vecH := by
  obtain ⟨g, hg, hPg⟩ := (push_iff_commute happyGroup Pure.card_elems_happyGroup A P hP).mpr hc
  exact ⟨g, hg, hPg, push_vec happyGroup hg P vecH_mem_codespace⟩

/-- `AllPush A` iff `S_A` is trivial. -/
theorem allPush_iff_trivial (A : Finset (Fin 42)) :
    AllPush A ↔ ∀ g ∈ regionSet happyGroup A, g = 1 := by
  rw [trivial_iff_allPush happyGroup Pure.card_elems_happyGroup A]
  refine forall_congr' fun P => forall_congr' fun hP => ?_
  rw [net_push_iff A P hP, push_iff_commute happyGroup Pure.card_elems_happyGroup A P hP]

lemma popc_interval : ∀ s < 42, ∀ len < 42, popc 42 (interval s len) = len := by
  have h : allBelow 42 (fun s => allBelow 42 (fun len => popc 42 (interval s len) == len)) =
      true := by decide +kernel
  intro s hs len hl
  have := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h s hs) len hl
  simpa using this

lemma card_R (s len : ℕ) (hs : s < 42) (hl : len < 42) : (R s len).card = len := by
  rw [card_regionOf, popc_interval s hs len hl]

/-- **Every Pauli on a contiguous region pushes to the complement iff min cut = |A|.** -/
theorem net_allPush_iff_mincut (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h42 : len < 42) :
    AllPush (R s len) ↔ IsMinCut (interval s len) len := by
  have hmc := happy_rt_contracted.2.2.2.2.2 s hs len h0 h42
  rw [allPush_iff_trivial, trivial_iff_stabEntropy, card_R s len hs h42]
  constructor
  · intro h; rw [h] at hmc; exact hmc
  · intro h; exact isMinCut_unique hmc h

/-- **Network isometry on a contiguous region iff min cut = |A|.** `ρ_A = I / 2^{|A|}`: the
    state is proportional to an isometry from the legs of `A` to the legs of `Aᶜ`. -/
theorem net_isometry_iff_mincut (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h42 : len < 42) :
    reducedState (R s len) vecH = ((2 : ℂ) ^ len)⁻¹ • 1 ↔ IsMinCut (interval s len) len := by
  rw [← net_allPush_iff_mincut s hs len h0 h42, allPush_iff_trivial,
    trivial_iff_reducedState happyGroup Pure.card_elems_happyGroup vecH_mem_codespace vecH_ne_zero,
    card_R s len hs h42]

/-! ## Which contiguous regions are isometric -/

/-- the certified min-cut value of region `(s, len)` (the parent's cut certificate) -/
noncomputable def cutVal (s len : ℕ) : ℕ := cut (interval s len) (certFor s len).1

lemma cutVal_isMinCut (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h42 : len < 42) :
    IsMinCut (interval s len) (cutVal s len) := by
  have h := (allBelow_iff _ _).1 (rt_rows s hs) (len - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h
  simp only [regionOK, Bool.and_eq_true] at h
  exact cutCertOK_sound _ _ _ _ h.2

lemma allPush_iff_cutVal (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h42 : len < 42) :
    AllPush (R s len) ↔ cutVal s len = len := by
  rw [net_allPush_iff_mincut s hs len h0 h42]
  have hc := cutVal_isMinCut s hs len h0 h42
  exact ⟨fun h => isMinCut_unique hc h, fun h => by rw [h] at hc; exact hc⟩

/-- the 1722 contiguous regions, as `(start, length)` pairs -/
def regions : Finset (ℕ × ℕ) := Finset.range 42 ×ˢ Finset.Ioo 0 42

theorem card_regions : regions.card = 1722 := by
  rw [regions, Finset.card_product, Finset.card_range, Nat.card_Ioo]

lemma regions_count_cutVal :
    (regions.filter (fun p => cutVal p.1 p.2 = p.2)).card = 210 := by
  decide +kernel

open Classical in
/-- **Exactly 210 of the 1722 contiguous boundary regions are isometric**: on those, and only
    those, every Pauli can be pushed to the complement (equivalently `ρ_A = I / 2^{|A|}`). -/
theorem net_isometric_count : (regions.filter (fun p => AllPush (R p.1 p.2))).card = 210 := by
  rw [← regions_count_cutVal]
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [regions, Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp
  exact allPush_iff_cutVal p.1 hp.1 p.2 hp.2.1 hp.2.2

lemma short_cutVal : ∀ s < 42, ∀ len, 0 < len → len ≤ 3 → cutVal s len = len := by
  have h : allBelow 42 (fun s => allBelow 3 (fun j => cutVal s (j + 1) == j + 1)) = true := by
    decide +kernel
  intro s hs len h0 h3
  have := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h s hs) (len - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at this
  simpa using this

lemma long_cutVal : ∀ s < 42, ∀ len, 8 ≤ len → len < 42 → cutVal s len ≠ len := by
  have h : allBelow 42 (fun s => allBelow 34 (fun j => cutVal s (j + 8) != j + 8)) = true := by
    decide +kernel
  intro s hs len h8 h42
  have := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h s hs) (len - 8) (by omega)
  rw [Nat.sub_add_cancel h8] at this
  simpa using this

/-- Every contiguous region of at most 3 boundary legs is isometric. -/
theorem net_short_regions (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h3 : len ≤ 3) :
    AllPush (R s len) ∧ reducedState (R s len) vecH = ((2 : ℂ) ^ len)⁻¹ • 1 := by
  have h := (allPush_iff_cutVal s hs len h0 (by omega)).mpr (short_cutVal s hs len h0 h3)
  refine ⟨h, ?_⟩
  rw [net_isometry_iff_mincut s hs len h0 (by omega), ← net_allPush_iff_mincut s hs len h0
    (by omega)]
  exact h

/-- No contiguous region of 8 or more boundary legs is isometric: some Pauli on it cannot be
    pushed to the complement. -/
theorem net_long_regions (s : ℕ) (hs : s < 42) (len : ℕ) (h8 : 8 ≤ len) (h42 : len < 42) :
    ¬ AllPush (R s len) := by
  rw [allPush_iff_cutVal s hs len (by omega) h42]
  exact long_cutVal s hs len h8 h42

end HappyQEC.NetPush
