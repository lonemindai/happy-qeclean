/-
  HappyQEC/PushCount.lean — how many Paulis on a region can be pushed (a
  strengthening of the network result).

  Paulis up to phase are QECLean symplectic vectors. For a stabilizer group `S` and a region
  `A`, `pushSpace S A` is the set of vectors `p` supported on `A` for which some stabilizer
  `g ∈ S` makes `p + vec(g)` supported on `Aᶜ` (`mem_pushSpace_iff_vec`), i.e. the Paulis on
  `A` that can be pushed to `Aᶜ` (`mem_pushSpace_iff` in group-element form).

  * `pushSpace_eq_map`: it is the restriction of `S` to `A` (QECLean's `sympImage` with the
    columns of `Aᶜ` zeroed).
  * `card_pushSpace_mul` (any full `S`): `#pushable(A) · |S_{Aᶜ}| = 2^n`.
  * `net_push_count` (13-tile HaPPY state, each of the 1722 contiguous regions): exactly
    `2^(|A| + mincut(A))` of the `4^{|A|}` Paulis on `A` (up to phase) can be pushed to `Aᶜ`.
-/
import HappyQEC.NetPush

set_option autoImplicit false

namespace HappyQEC.PushCount

open Quantum Quantum.StabilizerGroup Quantum.NQubitPauliOperator Quantum.NQubitPauliGroupElement
open Matrix Module HappyQEC HappyQEC.PartialTrace HappyQEC.Pushing HappyQEC.MinCut
open HappyQEC.Boundary HappyQEC.HappyState HappyQEC.HappyVN HappyQEC.NetPush

variable {n : ℕ}

/-- the symplectic vectors of the Paulis on `A` that can be pushed to `Aᶜ` -/
noncomputable def pushSpace (S : StabilizerGroup n) (A : Finset (Fin n)) :
    Submodule (ZMod 2) (Fin (n + n) → ZMod 2) :=
  (S.sympImage ⊔ supp Aᶜ) ⊓ supp A

lemma zeroCols_add (A : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) :
    zeroCols Aᶜ v + zeroCols A v = v := by
  funext c
  simp only [Pi.add_apply, zeroCols_apply, Finset.mem_compl]
  by_cases h : colQubit c ∈ A <;> simp [h]

lemma zeroCols_compl_mem (A : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) :
    zeroCols Aᶜ v ∈ supp A := by
  rw [supp, LinearMap.mem_ker]
  funext c
  simp only [zeroCols_apply, Finset.mem_compl, Pi.zero_apply]
  by_cases h : colQubit c ∈ A <;> simp [h]

lemma zeroCols_mem_compl (A : Finset (Fin n)) (v : Fin (n + n) → ZMod 2) :
    zeroCols A v ∈ supp Aᶜ := by
  rw [supp, LinearMap.mem_ker]
  funext c
  simp only [zeroCols_apply, Finset.mem_compl, Pi.zero_apply]
  by_cases h : colQubit c ∈ A <;> simp [h]

lemma zeroCols_compl_of_mem {A : Finset (Fin n)} {p : Fin (n + n) → ZMod 2} (hp : p ∈ supp A) :
    zeroCols Aᶜ p = p := by
  rw [mem_supp_iff] at hp
  funext c
  simp only [zeroCols_apply, Finset.mem_compl]
  split_ifs with h
  · rfl
  · exact (hp c h).symm

/-- **The pushable Paulis on `A` are the restriction of `S` to `A`.** -/
theorem pushSpace_eq_map (S : StabilizerGroup n) (A : Finset (Fin n)) :
    pushSpace S A = S.sympImage.map (zeroCols Aᶜ) := by
  ext p
  constructor
  · rintro ⟨hsup, hA⟩
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hsup
    refine ⟨w, hw, ?_⟩
    have hu0 : zeroCols Aᶜ u = 0 := hu
    have := zeroCols_compl_of_mem hA
    rw [map_add, hu0, add_zero] at this
    exact this
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Submodule.mem_sup.mpr ⟨w, hw, zeroCols A w, zeroCols_mem_compl A w, ?_⟩,
      zeroCols_compl_mem A w⟩
    have h := zeroCols_add A w
    have hww : ∀ x : Fin (n + n) → ZMod 2, x + x = 0 := fun x =>
      funext fun j => CharTwo.add_self_eq_zero (x j)
    calc w + zeroCols A w = (zeroCols Aᶜ w + zeroCols A w) + zeroCols A w := by rw [h]
      _ = zeroCols Aᶜ w + (zeroCols A w + zeroCols A w) := by rw [add_assoc]
      _ = zeroCols Aᶜ w := by rw [hww, add_zero]

/-- membership, vector form: `p` is supported on `A` and some stabilizer moves it onto `Aᶜ` -/
theorem mem_pushSpace_iff_vec (S : StabilizerGroup n) (A : Finset (Fin n))
    (p : Fin (n + n) → ZMod 2) :
    p ∈ pushSpace S A ↔ p ∈ supp A ∧ ∃ g ∈ S.toSubgroup, p + toSymplectic g.operators ∈ supp Aᶜ := by
  have hww : ∀ x : Fin (n + n) → ZMod 2, x + x = 0 := fun x =>
    funext fun j => CharTwo.add_self_eq_zero (x j)
  constructor
  · rintro ⟨hsup, hA⟩
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨g, hg, hgw⟩ := (mem_sympImage_iff S w).mp hw
    refine ⟨hA, g, hg, ?_⟩
    rw [hgw, ← hwu, add_comm w u, add_assoc, hww, add_zero]
    exact hu
  · rintro ⟨hA, g, hg, hpg⟩
    refine ⟨Submodule.mem_sup.mpr ⟨toSymplectic g.operators,
      (mem_sympImage_iff S _).mpr ⟨g, hg, rfl⟩, _, hpg, ?_⟩, hA⟩
    rw [add_comm p, ← add_assoc, hww, zero_add]

/-- membership, group-element form: exactly the Paulis of `push_iff_commute` -/
theorem mem_pushSpace_iff (S : StabilizerGroup n) (A : Finset (Fin n))
    (P : NQubitPauliGroupElement n) :
    toSymplectic P.operators ∈ pushSpace S A ↔
      IdOff A P ∧ ∃ g ∈ S.toSubgroup, IdOff Aᶜ (P * g) := by
  rw [mem_pushSpace_iff_vec, idOff_iff_supp]
  simp only [idOff_iff_supp, toSymplectic_mul_ops]

lemma natCard_submodule (W : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)) :
    Nat.card W = 2 ^ finrank (ZMod 2) W :=
  (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)).trans (by rw [Nat.card_zmod])

/-- **Counting pushable Paulis, any full stabilizer group**: `#pushable(A) · |S_{Aᶜ}| = 2^n`. -/
theorem card_pushSpace_mul (S : StabilizerGroup n) (hS : (elems S).card = 2 ^ n)
    (A : Finset (Fin n)) :
    Nat.card (pushSpace S A) * Nat.card (regionSet S Aᶜ) = 2 ^ n := by
  rw [natCard_submodule, card_regionSet, pushSpace_eq_map, finrank_sympImage_of_card S hS,
    ← pow_add]
  congr 1
  have : finrank (ZMod 2) (S.sympImage.map (zeroCols Aᶜ)) ≤ finrank (ZMod 2) S.sympImage :=
    Submodule.finrank_map_le _ _
  rw [finrank_sympImage_of_card S hS] at this
  omega

/-! ## The 13-tile network -/

lemma cutVal_pos : ∀ s < 42, ∀ len, 0 < len → len < 42 → 0 < cutVal s len := by
  have h : allBelow 42 (fun s => allBelow 41 (fun j => decide (0 < cutVal s (j + 1)))) = true := by
    decide +kernel
  intro s hs len h0 h42
  have := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h s hs) (len - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at this
  simpa using this

/-- **Exactly `2^(|A| + mincut(A))` Paulis on each contiguous region can be pushed.** On the
    13-tile HaPPY state, for each of the 1722 contiguous boundary regions `A` with min cut `c`,
    the Paulis on `A` (up to phase) that have an equivalent stabilizer-multiplied operator on
    `Aᶜ` number exactly `2^(|A| + c)`, out of `4^{|A|}`. -/
theorem net_push_count (s : ℕ) (hs : s < 42) (len : ℕ) (h0 : 0 < len) (h42 : len < 42)
    (c : ℕ) (hc : IsMinCut (interval s len) c) :
    Nat.card (pushSpace happyGroup (R s len)) = 2 ^ (len + c) := by
  have hcv : c = cutVal s len := isMinCut_unique hc (cutVal_isMinCut s hs len h0 h42)
  have hpos := cutVal_pos s hs len h0 h42
  -- `stabEntropy (Aᶜ) = stabEntropy A = c`
  have hrt := happy_rt_contracted.2.2.2.2.2 s hs len h0 h42
  have hEA : stabEntropy happyGroup (R s len) = c := isMinCut_unique hrt hc
  have hEc : stabEntropy happyGroup (R s len)ᶜ = c := by
    rw [happyGroup_entropy, ← stabEntropy_compl_presentation presentation, ← happyGroup_entropy, hEA]
  -- the finrank of the pushable space
  have hcard := card_regionSet happyGroup (R s len)ᶜ
  rw [Pure.finrank_sympImage_happyGroup, ← pushSpace_eq_map] at hcard
  have hle : finrank (ZMod 2) (pushSpace happyGroup (R s len)) ≤ 42 := by
    have h := Submodule.finrank_map_le (zeroCols (R s len)ᶜ) happyGroup.sympImage
    rw [Pure.finrank_sympImage_happyGroup] at h
    rw [pushSpace_eq_map]; exact h
  have hcompl : (R s len)ᶜ.card = 42 - len := by
    rw [Finset.card_compl, Fintype.card_fin, card_R s len hs h42]
  rw [stabEntropy, hcard, Nat.log_pow (by norm_num), hcompl] at hEc
  rw [natCard_submodule]
  congr 1
  omega

end HappyQEC.PushCount
