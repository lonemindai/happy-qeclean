/-
  HappyQEC/S4/Peel.lean — HaPPY RT for every radius, stage S4.

  Generic facts about peelable sets (`CutBound.Peelable`, S5):
  * monotone in the boundary set (`Peelable.monoA`);
  * adding a batch of tiles that each have ≥ 3 reached legs (`Peelable.batch`);
  * from at most two boundary legs nothing is peelable (`Peelable.eq_empty_of_card_le_two`);
  * `Split P A` (the body of `PeelSplit`) is symmetric under complement (`Split.compl`);
  * **lift**: a set peelable in `P` from `C` stays peelable in `step P` once the edge tiles of `C`
    are peeled (`lift`);
  * reached-leg counts of a ring tile of `step P` (`rc_ringE`, `rc_ringV`).
-/
import HappyQEC.S4.Ring
import HappyQEC.S4.Arc

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

open CutBound

/-- Reached-leg count of tile `t` from boundary set `A` and tile set `S`. -/
def rc (P : Patch) (A : Finset (Fin P.bnd.length)) (S : Finset ℕ) (t : ℕ) : ℕ :=
  ((Finset.range 6).filter fun l => Reached P A S t l).card

/-- The body of `PeelSplit`, for any patch. -/
def Split (P : Patch) (A : Finset (Fin P.bnd.length)) : Prop :=
  ∃ M W : Finset ℕ, Peelable P A M ∧ Peelable P Aᶜ W ∧ ∀ t < P.nT, t ∈ M ∨ t ∈ W

section generic

variable {P : Patch}

theorem reached_monoA {A A' : Finset (Fin P.bnd.length)} (hA : A ⊆ A') {S : Finset ℕ} {t l : ℕ}
    (h : Reached P A S t l) : Reached P A' S t l := by
  rcases h with ⟨b, hb, h1, h2⟩ | h
  · exact Or.inl ⟨b, hA hb, h1, h2⟩
  · exact Or.inr h

theorem Peelable.monoA {A A' : Finset (Fin P.bnd.length)} (hA : A ⊆ A') {M : Finset ℕ}
    (h : Peelable P A M) : Peelable P A' M := by
  induction h with
  | empty => exact Peelable.empty
  | add _ hS ht h3 ih =>
    refine Peelable.add ih hS ht (le_trans h3 (Finset.card_le_card ?_))
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, reached_monoA hA hl.2⟩

theorem rc_mono {A : Finset (Fin P.bnd.length)} {S S' : Finset ℕ} (h : S ⊆ S') (t : ℕ) :
    rc P A S t ≤ rc P A S' t :=
  Finset.card_le_card (fun l hl => by
    rw [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, reached_mono h hl.2⟩)

theorem Peelable.batch {A : Finset (Fin P.bnd.length)} {S : Finset ℕ} (hS : Peelable P A S)
    (X : Finset ℕ) (hX : ∀ t ∈ X, t < P.nT ∧ 3 ≤ rc P A S t) : Peelable P A (S ∪ X) := by
  classical
  induction X using Finset.induction_on with
  | empty => simpa using hS
  | @insert a X ha ih =>
    have hX' := ih (fun t ht => hX t (Finset.mem_insert_of_mem ht))
    have haX := hX a (Finset.mem_insert_self a X)
    rw [Finset.union_insert]
    by_cases hmem : a ∈ S ∪ X
    · rw [Finset.insert_eq_of_mem hmem]; exact hX'
    · exact Peelable.add hX' hmem haX.1 (le_trans haX.2 (rc_mono Finset.subset_union_left a))

theorem rc_empty_le (A : Finset (Fin P.bnd.length)) (t : ℕ) : rc P A ∅ t ≤ A.card := by
  classical
  unfold rc
  calc _ ≤ (A.image fun b => (P.bnd.get b).2.1).card := by
        apply Finset.card_le_card
        intro l hl
        rw [Finset.mem_filter] at hl
        rcases hl.2 with ⟨b, hb, _, h2⟩ | ⟨q, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
        · exact Finset.mem_image.mpr ⟨b, hb, h2⟩
        · simp at h
        · simp at h
    _ ≤ A.card := Finset.card_image_le

theorem Peelable.eq_empty_of_card_le_two {A : Finset (Fin P.bnd.length)} (hA : A.card ≤ 2)
    {M : Finset ℕ} (h : Peelable P A M) : M = ∅ := by
  induction h with
  | empty => rfl
  | @add S t _ _ _ h3 ih =>
    subst ih
    have := rc_empty_le (P := P) A t
    unfold rc at this
    omega

theorem Split.compl {A : Finset (Fin P.bnd.length)} (h : Split P A) : Split P Aᶜ := by
  obtain ⟨M, W, hM, hW, hc⟩ := h
  exact ⟨W, M, hW, by rwa [compl_compl], fun t ht => (hc t ht).symm⟩

end generic

/-! ## One layer -/

section step

variable (P : Patch)

/-- Ring tiles. -/
abbrev xs : List RT := ringOf P.bnd

theorem step_internal : (step P).internal =
    P.internal ++ inwardOf P.nT (ringOf P.bnd) ++ radialOf P.nT (ringOf P.bnd) := rfl

theorem step_bnd : (step P).bnd = outerOf P.nT (ringOf P.bnd) := rfl

theorem step_nT : (step P).nT = P.nT + (ringOf P.bnd).length := rfl

theorem step_bnd_length : (step P).bnd.length = ((ringOf P.bnd).map oc).sum := by
  rw [step_bnd, outerOf_length']

/-- **Lift.** A set peelable in `P` from `C` is peelable in `step P` after a ring set `Mr`
    containing the edge tile of every leg of `C`. -/
theorem lift {C : Finset (Fin P.bnd.length)} {M' : Finset ℕ} (hM' : Peelable P C M')
    {A : Finset (Fin (step P).bnd.length)} {Mr : Finset ℕ} (hMr : Peelable (step P) A Mr)
    (hge : ∀ t ∈ Mr, P.nT ≤ t)
    (hC : ∀ b ∈ C, P.nT + epos P.bnd b ∈ Mr) : Peelable (step P) A (Mr ∪ M') := by
  induction hM' with
  | empty => simpa using hMr
  | @add S t _ htS ht h3 ih =>
    rw [Finset.union_insert]
    refine Peelable.add ih ?_ (by rw [step_nT]; omega) (le_trans h3 (Finset.card_le_card ?_))
    · rw [Finset.mem_union]; rintro (h | h)
      · have := hge t h; omega
      · exact htS h
    · intro l hl
      rw [Finset.mem_filter] at hl ⊢
      refine ⟨hl.1, ?_⟩
      rcases hl.2 with ⟨b, hb, h1, h2⟩ | ⟨q, hq, hq'⟩
      · right
        have hbl : (b : ℕ) < P.bnd.length := b.2
        refine ⟨((P.bnd.get b).1, (P.bnd.get b).2.1, P.nT + epos P.bnd b, 0), ?_,
          Or.inl ⟨h1, h2, Finset.mem_union_left _ (hC b hb)⟩⟩
        rw [step_internal]
        apply List.mem_append_left; apply List.mem_append_right
        have := inward_mem P.nT (ringOf P.bnd) (epos P.bnd b) (epos_lt _ _ hbl) _ _
          (epos_getElem _ _ hbl)
        simpa using this
      · right
        refine ⟨q, ?_, ?_⟩
        · rw [step_internal]; exact List.mem_append_left _ (List.mem_append_left _ hq)
        · rcases hq' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · exact Or.inl ⟨a1, a2, Finset.mem_union_right _ a3⟩
          · exact Or.inr ⟨a1, a2, Finset.mem_union_right _ a3⟩

/-- Indicator. -/
def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem ind_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all

theorem card_filter_range6 (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range 6).filter p).card =
      ind (p 0) + ind (p 1) + ind (p 2) + ind (p 3) + ind (p 4) + ind (p 5) := by
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, ind]

/-- Position `p` of the new boundary is in `X`. -/
def posIn (X : Finset (Fin (step P).bnd.length)) (p : ℕ) : Prop :=
  ∃ h : p < (step P).bnd.length, (⟨p, h⟩ : Fin _) ∈ X

instance (X : Finset (Fin (step P).bnd.length)) (p : ℕ) : Decidable (posIn P X p) := by
  unfold posIn; infer_instance

/-- Outer legs of ring tile `j` in `X`. -/
def cntO (X : Finset (Fin (step P).bnd.length)) (j : ℕ) (o : ℕ) : ℕ :=
  (List.range o).countP fun k => decide (posIn P X (off (ringOf P.bnd) j + k))

theorem reached_outer (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length) (k : ℕ) (hk : k < oc (ringOf P.bnd)[j])
    (h : posIn P X (off (ringOf P.bnd) j + k)) : Reached (step P) X S (P.nT + j) (2 + k) := by
  obtain ⟨hp, hmem⟩ := h
  obtain ⟨m, hm⟩ := outerOf_getElem? P.nT (ringOf P.bnd) j hj k hk
  have hp' : off (ringOf P.bnd) j + k < (outerOf P.nT (ringOf P.bnd)).length := hp
  rw [List.getElem?_eq_getElem hp'] at hm
  have hm' := Option.some.inj hm
  have hget : (step P).bnd.get ⟨_, hp⟩ = (P.nT + j, 2 + k, m) := by
    rw [List.get_eq_getElem]; exact hm'
  left
  refine ⟨⟨_, hp⟩, hmem, ?_⟩
  rw [hget]
  exact ⟨rfl, rfl⟩

theorem prev_succ (N j : ℕ) (hj : j < N) : ((j + N - 1) % N + 1) % N = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega), show N - 1 + 1 = N by omega,
      Nat.mod_self]
  · have h1 : (j + N - 1) % N = j - 1 := by
      rw [show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j - 1 < N by omega)
    rw [h1, show j - 1 + 1 = j by omega]
    exact Nat.mod_eq_of_lt hj

theorem reached_of_mem2 {X : Finset (Fin (step P).bnd.length)} {S : Finset ℕ} {t l : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ (step P).internal) (h1 : q.2.2.1 = t) (h2 : q.2.2.2 = l)
    (h3 : q.1 ∈ S) : Reached (step P) X S t l := Or.inr ⟨q, hq, Or.inr ⟨h1, h2, h3⟩⟩

theorem reached_of_mem1 {X : Finset (Fin (step P).bnd.length)} {S : Finset ℕ} {t l : ℕ}
    {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ (step P).internal) (h1 : q.1 = t) (h2 : q.2.1 = l)
    (h3 : q.2.2.1 ∈ S) : Reached (step P) X S t l := Or.inr ⟨q, hq, Or.inl ⟨h1, h2, h3⟩⟩

theorem radial_mem_step (j : ℕ) (hj : j < (ringOf P.bnd).length) :
    (P.nT + j, rightLeg (ringOf P.bnd)[j], P.nT + (j + 1) % (ringOf P.bnd).length, 1) ∈
      (step P).internal := by
  rw [step_internal]; exact List.mem_append_right _ (radial_mem P.nT (ringOf P.bnd) j hj)

theorem inward_mem_step (j : ℕ) (hj : j < (ringOf P.bnd).length) (t l : ℕ)
    (he : (ringOf P.bnd)[j] = .E t l) : (t, l, P.nT + j, 0) ∈ (step P).internal := by
  rw [step_internal]
  exact List.mem_append_left _ (List.mem_append_right _ (inward_mem P.nT (ringOf P.bnd) j hj t l he))

theorem reached_prev (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length)
    (h : P.nT + (j + (ringOf P.bnd).length - 1) % (ringOf P.bnd).length ∈ S) :
    Reached (step P) X S (P.nT + j) 1 := by
  have hmem := radial_mem_step P ((j + (ringOf P.bnd).length - 1) % (ringOf P.bnd).length)
    (Nat.mod_lt _ (by omega))
  rw [prev_succ _ j hj] at hmem
  exact reached_of_mem2 P hmem rfl rfl h

theorem reached_next (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length)
    (h : P.nT + (j + 1) % (ringOf P.bnd).length ∈ S) :
    Reached (step P) X S (P.nT + j) (rightLeg (ringOf P.bnd)[j]) :=
  reached_of_mem1 P (radial_mem_step P j hj) rfl rfl h

theorem reached_inward (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length) (t l : ℕ) (he : (ringOf P.bnd)[j] = .E t l) (h : t ∈ S) :
    Reached (step P) X S (P.nT + j) 0 :=
  reached_of_mem2 P (inward_mem_step P j hj t l he) rfl rfl h

theorem countP3 (p : ℕ → Prop) [DecidablePred p] :
    (List.range 3).countP (fun k => decide (p k)) = ind (p 0) + ind (p 1) + ind (p 2) := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, ind]
  split_ifs <;> omega

theorem countP4 (p : ℕ → Prop) [DecidablePred p] :
    (List.range 4).countP (fun k => decide (p k)) = ind (p 0) + ind (p 1) + ind (p 2) + ind (p 3) := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, ind]
  split_ifs <;> omega

/-- Reached legs of an edge ring tile. -/
theorem rc_ringE (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length) (t l : ℕ) (he : (ringOf P.bnd)[j] = .E t l) :
    cntO P X j 3 + ind (P.nT + (j + (ringOf P.bnd).length - 1) % (ringOf P.bnd).length ∈ S) +
      ind (P.nT + (j + 1) % (ringOf P.bnd).length ∈ S) + ind (t ∈ S) ≤ rc (step P) X S (P.nT + j) := by
  have hoc : oc (ringOf P.bnd)[j] = 3 := by simp [he, oc]
  have hR : rightLeg (ringOf P.bnd)[j] = 5 := by simp [he, rightLeg]
  have hc := countP3 (fun k => posIn P X (off (ringOf P.bnd) j + k))
  simp only [Nat.add_zero] at hc
  unfold rc cntO
  rw [hc, card_filter_range6]
  have h0 := ind_le (p := t ∈ S) (q := Reached (step P) X S (P.nT + j) 0)
    (reached_inward P X S j hj t l he)
  have h1 := ind_le (q := Reached (step P) X S (P.nT + j) 1) (reached_prev P X S j hj)
  have h5 : ind (P.nT + (j + 1) % (ringOf P.bnd).length ∈ S) ≤
      ind (Reached (step P) X S (P.nT + j) 5) := by
    rw [← hR]; exact ind_le (reached_next P X S j hj)
  have hk : ∀ k < 3, ind (posIn P X (off (ringOf P.bnd) j + k)) ≤
      ind (Reached (step P) X S (P.nT + j) (2 + k)) := fun k hk =>
    ind_le (reached_outer P X S j hj k (by rw [hoc]; exact hk))
  have k0 := hk 0 (by norm_num)
  have k1 := hk 1 (by norm_num)
  have k2 := hk 2 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at k0 k1 k2
  omega

/-- Reached legs of a vertex ring tile. -/
theorem rc_ringV (X : Finset (Fin (step P).bnd.length)) (S : Finset ℕ) (j : ℕ)
    (hj : j < (ringOf P.bnd).length) (he : (ringOf P.bnd)[j] = .V) :
    cntO P X j 4 + ind (P.nT + (j + (ringOf P.bnd).length - 1) % (ringOf P.bnd).length ∈ S) +
      ind (P.nT + (j + 1) % (ringOf P.bnd).length ∈ S) ≤ rc (step P) X S (P.nT + j) := by
  have hoc : oc (ringOf P.bnd)[j] = 4 := by simp [he, oc]
  have hR : rightLeg (ringOf P.bnd)[j] = 0 := by simp [he, rightLeg]
  have hc := countP4 (fun k => posIn P X (off (ringOf P.bnd) j + k))
  simp only [Nat.add_zero] at hc
  unfold rc cntO
  rw [hc, card_filter_range6]
  have h1 := ind_le (q := Reached (step P) X S (P.nT + j) 1) (reached_prev P X S j hj)
  have h0 : ind (P.nT + (j + 1) % (ringOf P.bnd).length ∈ S) ≤
      ind (Reached (step P) X S (P.nT + j) 0) := by
    rw [← hR]; exact ind_le (reached_next P X S j hj)
  have hk : ∀ k < 4, ind (posIn P X (off (ringOf P.bnd) j + k)) ≤
      ind (Reached (step P) X S (P.nT + j) (2 + k)) := fun k hk =>
    ind_le (reached_outer P X S j hj k (by rw [hoc]; exact hk))
  have k0 := hk 0 (by norm_num)
  have k1 := hk 1 (by norm_num)
  have k2 := hk 2 (by norm_num)
  have k3 := hk 3 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at k0 k1 k2 k3
  omega

end step

end S4
end HappyQEC.Tiling
