/-
  HappyQEC/S5/LowerBound.lean — HaPPY RT for every radius, stage S5.

  **Entropy ≥ cut, generic form (GF(2) counting, no state).**  Same data as S2's CutBound.lean:
  a tile map `bits`, choices `c`, matched choices `Mt`, boundary restriction `rB`.

  *Peelable sets* (the "circuit"): a tile set `M` is peelable from a boundary set `A` if its tiles
  can be listed so that each tile, when it is reached, has at least 3 of its 6 legs that are
  boundary legs in `A` or glued to tiles listed before it.  This is HaPPY's greedy step
  (Pastawski–Yoshida–Harlow–Preskill 2015, Sec. 4): a perfect tensor with ≥ 3 known legs is pushed.

  Theorem `card_mul_le`: if `M` is peelable from `A`, `W` is peelable from the complement of `A`,
  and every tile lies in `M` or in `W`, then any set `T` of boundary restrictions of matched
  choices supported in `A` satisfies `|T| · 2^cut(A, M) ≤ 2^|A|`; so `|A| − log₂ |T| ≥ cut(A, M)`.

  Proof.
  * (forcing) a matched choice that is the identity off `A` on the boundary is zero on every tile
    of `W`: each tile of `W` has ≥ 3 legs where it is already known to be the identity, and a
    perfect tile that is the identity on 3 legs is the identity (`zero_of_peel`);
  * (circuit) the constraint map of `M` (glued edges touching `M`, boundary legs of `M`-tiles
    outside `A`) is onto: tiles are fixed from the last-peeled one back, and each has at most 3
    constrained legs, where the tile can take any value (`surj_peel`);
  * so the matched choices supported in `A` inject into the kernel of an onto GF(2)-linear map,
    whose size is `64^|M| / 4^#slots = 2^(|A| − cut)` by S2's leg identity.
-/
import HappyQEC.S2.CutBound

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace CutBound

/-! ## Peelable tile sets -/

/-- Leg `(t, l)` is *reached* from the boundary set `A` and the tile set `S`: it is a boundary leg
    in `A`, or it is glued to a tile of `S`. -/
def Reached (P : Patch) (A : Finset (Fin P.bnd.length)) (S : Finset ℕ) (t l : ℕ) : Prop :=
  (∃ b : Fin P.bnd.length, b ∈ A ∧ (P.bnd.get b).1 = t ∧ (P.bnd.get b).2.1 = l) ∨
  (∃ q ∈ P.internal, (q.1 = t ∧ q.2.1 = l ∧ q.2.2.1 ∈ S) ∨ (q.2.2.1 = t ∧ q.2.2.2 = l ∧ q.1 ∈ S))

instance (P : Patch) (A : Finset (Fin P.bnd.length)) (S : Finset ℕ) (t l : ℕ) :
    Decidable (Reached P A S t l) := by
  unfold Reached; infer_instance

/-- `M` is peelable from `A`: built tile by tile, each new tile having ≥ 3 reached legs. -/
inductive Peelable (P : Patch) (A : Finset (Fin P.bnd.length)) : Finset ℕ → Prop
  | empty : Peelable P A ∅
  | add {S : Finset ℕ} {t : ℕ} : Peelable P A S → t ∉ S → t < P.nT →
      3 ≤ ((Finset.range 6).filter fun l => Reached P A S t l).card → Peelable P A (insert t S)

theorem Peelable.lt {P : Patch} {A : Finset (Fin P.bnd.length)} {M : Finset ℕ}
    (h : Peelable P A M) : ∀ t ∈ M, t < P.nT := by
  induction h with
  | empty => simp
  | add _ _ ht _ ih =>
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht
    · exact ih u hu

/-! ## Uniqueness facts from the leg partition -/

theorem allLegs_nodup (P : Patch) : (allLegs P).Nodup := by
  unfold allLegs
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => List.Nodup.map (fun a b h => by simpa using h) List.nodup_range, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne List.nodup_range
  intro a _ b _ hab x hx hx'
  simp only [List.mem_map, List.mem_range] at hx hx'
  obtain ⟨l, _, rfl⟩ := hx
  obtain ⟨l', _, h⟩ := hx'
  simp only [Prod.mk.injEq] at h
  exact hab h.1.symm

theorem mem_allLegs_lt {P : Patch} {x : ℕ × ℕ} (h : x ∈ allLegs P) : x.1 < P.nT ∧ x.2 < 6 := by
  unfold allLegs at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨t, ht, l, hl, rfl⟩ := h
  exact ⟨ht, hl⟩

section partition

variable {P : Patch} (hpart : LegsPartition P)
include hpart

theorem legEnds_nodup : (legEnds P).Nodup := hpart.nodup_iff.mpr (allLegs_nodup P)

theorem bnd_internal_disj (b : Fin P.bnd.length) (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ P.internal)
    (h : ((P.bnd.get b).1, (P.bnd.get b).2.1) = (q.1, q.2.1) ∨
      ((P.bnd.get b).1, (P.bnd.get b).2.1) = (q.2.2.1, q.2.2.2)) : False := by
  have hn := legEnds_nodup hpart
  unfold legEnds at hn
  rw [List.nodup_append] at hn
  have h1 : ((P.bnd.get b).1, (P.bnd.get b).2.1) ∈ P.bnd.map (fun b => (b.1, b.2.1)) :=
    List.mem_map.mpr ⟨P.bnd.get b, List.get_mem P.bnd b, rfl⟩
  have h2 : ((P.bnd.get b).1, (P.bnd.get b).2.1) ∈
      P.internal.flatMap (fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]) := by
    rw [List.mem_flatMap]
    refine ⟨q, hq, ?_⟩
    rcases h with h | h <;> rw [h] <;> simp
  exact hn.2.2 _ h1 _ h2 rfl

theorem bnd_unique (b b' : Fin P.bnd.length) (h1 : (P.bnd.get b).1 = (P.bnd.get b').1)
    (h2 : (P.bnd.get b).2.1 = (P.bnd.get b').2.1) : b = b' := by
  have hn := legEnds_nodup hpart
  unfold legEnds at hn
  rw [List.nodup_append] at hn
  have hm := hn.1
  rw [List.nodup_iff_injective_get] at hm
  have e : (P.bnd.map (fun b => (b.1, b.2.1))).get ⟨b, by simp⟩ =
      (P.bnd.map (fun b => (b.1, b.2.1))).get ⟨b', by simp⟩ := by
    simp only [List.get_eq_getElem, List.getElem_map]
    simp only [List.get_eq_getElem] at h1 h2
    rw [h1, h2]
  have := hm e
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem internal_pairwise :
    P.internal.Pairwise (Function.onFun List.Disjoint fun q : ℕ × ℕ × ℕ × ℕ =>
      [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]) := by
  have hn := legEnds_nodup hpart
  unfold legEnds at hn
  rw [List.nodup_append] at hn
  exact (List.nodup_flatMap.mp hn.2.1).2

theorem internal_unique (q q' : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ P.internal) (hq' : q' ∈ P.internal)
    (x : ℕ × ℕ) (hx : x = (q.1, q.2.1) ∨ x = (q.2.2.1, q.2.2.2))
    (hx' : x = (q'.1, q'.2.1) ∨ x = (q'.2.2.1, q'.2.2.2)) : q = q' := by
  by_contra hne
  have hp := internal_pairwise hpart
  haveI : Std.Symm (Function.onFun List.Disjoint fun q : ℕ × ℕ × ℕ × ℕ =>
      [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hd : List.Disjoint [(q.1, q.2.1), (q.2.2.1, q.2.2.2)] [(q'.1, q'.2.1), (q'.2.2.1, q'.2.2.2)] :=
    hp.forall hq hq' hne
  have m1 : x ∈ [(q.1, q.2.1), (q.2.2.1, q.2.2.2)] := by rcases hx with h | h <;> rw [h] <;> simp
  have m2 : x ∈ [(q'.1, q'.2.1), (q'.2.2.1, q'.2.2.2)] := by
    rcases hx' with h | h <;> rw [h] <;> simp
  exact hd m1 m2

theorem internal_nodup : P.internal.Nodup := by
  have hp := internal_pairwise hpart
  refine List.Pairwise.imp (fun {a b} h hab => ?_) hp
  subst hab
  exact h (by simp : (a.1, a.2.1) ∈ [(a.1, a.2.1), (a.2.2.1, a.2.2.2)]) (by simp)

theorem end1_lt (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ P.internal) : q.1 < P.nT ∧ q.2.1 < 6 := by
  have h : (q.1, q.2.1) ∈ legEnds P := by
    unfold legEnds
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
  exact mem_allLegs_lt (hpart.mem_iff.mp h)

theorem end2_lt (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ P.internal) : q.2.2.1 < P.nT ∧ q.2.2.2 < 6 := by
  have h : (q.2.2.1, q.2.2.2) ∈ legEnds P := by
    unfold legEnds
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
  exact mem_allLegs_lt (hpart.mem_iff.mp h)

theorem bnd_lt (b : Fin P.bnd.length) : (P.bnd.get b).1 < P.nT ∧ (P.bnd.get b).2.1 < 6 := by
  have h : ((P.bnd.get b).1, (P.bnd.get b).2.1) ∈ legEnds P := by
    unfold legEnds
    exact List.mem_append_left _ (List.mem_map.mpr ⟨P.bnd.get b, List.get_mem P.bnd b, rfl⟩)
  exact mem_allLegs_lt (hpart.mem_iff.mp h)

end partition

/-! ## Algebra of `bx` -/

theorem bx_zero_left (a : Bool × Bool) : bx (false, false) a = a := by
  obtain ⟨x, z⟩ := a; cases x <;> cases z <;> rfl

theorem bx_zero_right (a : Bool × Bool) : bx a (false, false) = a := by
  obtain ⟨x, z⟩ := a; cases x <;> cases z <;> rfl

theorem bx_cancel_l : ∀ a b : Bool × Bool, bx a (bx b a) = b := by decide

theorem bx_cancel_r : ∀ a b : Bool × Bool, bx (bx b a) a = b := by decide

theorem bx_four : ∀ a b c d : Bool × Bool, bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by decide

theorem bx_eq_zero : ∀ a b : Bool × Bool, bx a b = (false, false) → a = b := by decide

/-! ## The generic lower bound -/

section generic

variable {bits : (Fin 6 → Bool) → ℕ → Bool × Bool}

/-- Perfect tile, surjective form: any ≤ 3 legs can take any values. -/
theorem surj3_of_perfect
    (hadd : ∀ (v w : Fin 6 → Bool) (l : ℕ),
      bits (fun j => xor (v j) (w j)) l = bx (bits v l) (bits w l))
    (hperf : ∀ v : Fin 6 → Bool, v ≠ (fun _ => false) →
      ((Finset.range 6).filter fun l => bits v l = (false, false)).card ≤ 2)
    (L : Finset ℕ) (hL : L ⊆ Finset.range 6) (hc : L.card ≤ 3) (τ : ℕ → Bool × Bool) :
    ∃ v : Fin 6 → Bool, ∀ l ∈ L, bits v l = τ l := by
  classical
  obtain ⟨L', hLL', hL'6, hL'c⟩ := Finset.exists_subsuperset_card_eq hL hc (by simp)
  let φ : (Fin 6 → Bool) → ({l // l ∈ L'} → Bool × Bool) := fun v l => bits v l.1
  have hinj : Function.Injective φ := by
    intro v w hvw
    by_contra hne
    have hne' : (fun j => xor (v j) (w j)) ≠ (fun _ => false) := by
      intro h
      apply hne
      funext j
      have := congrFun h j
      revert this
      cases v j <;> cases w j <;> simp
    have hp := hperf _ hne'
    have hsub : L' ⊆ (Finset.range 6).filter fun l => bits (fun j => xor (v j) (w j)) l = (false, false) := by
      intro l hl
      rw [Finset.mem_filter]
      refine ⟨hL'6 hl, ?_⟩
      rw [hadd]
      have := congrFun hvw ⟨l, hl⟩
      simp only [φ] at this
      rw [this, bx_self]
    have := Finset.card_le_card hsub
    omega
  have hcard : Fintype.card (Fin 6 → Bool) = Fintype.card ({l // l ∈ L'} → Bool × Bool) := by
    simp [Fintype.card_fun, hL'c]
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨v, hv⟩ := hbij.2 (fun l => τ l.1)
  refine ⟨v, fun l hl => ?_⟩
  have := congrFun hv ⟨l, hLL' hl⟩
  simpa [φ] using this

variable (hadd : ∀ (v w : Fin 6 → Bool) (l : ℕ),
  bits (fun j => xor (v j) (w j)) l = bx (bits v l) (bits w l))
variable (hperf : ∀ v : Fin 6 → Bool, v ≠ (fun _ => false) →
  ((Finset.range 6).filter fun l => bits v l = (false, false)).card ≤ 2)

include hadd in
theorem lb_of_zero (P : Patch) (c : Fin P.nT → Fin 6 → Bool) (S : Finset ℕ)
    (hz : ∀ t (ht : t < P.nT), t ∈ S → c ⟨t, ht⟩ = fun _ => false) (t l : ℕ) (ht : t ∈ S) :
    lb bits P c t l = (false, false) := by
  unfold lb
  split_ifs with h
  · rw [hz t h ht]; exact bits_zero hadd l
  · rfl

include hadd in
theorem lb_of_zero' (P : Patch) (c : Fin P.nT → Fin 6 → Bool) (S : Finset ℕ)
    (hz : ∀ t : Fin P.nT, (t : ℕ) ∉ S → c t = fun _ => false) (t l : ℕ) (ht : t ∉ S) :
    lb bits P c t l = (false, false) := by
  unfold lb
  split_ifs with h
  · rw [hz ⟨t, h⟩ ht]; exact bits_zero hadd l
  · rfl

include hadd hperf in
/-- **Forcing.** A matched choice that is the identity on the boundary off `A` is zero on every
    tile of a set peelable from the complement of `A`. -/
theorem zero_of_peel (P : Patch) {A : Finset (Fin P.bnd.length)} {W : Finset ℕ}
    (hW : Peelable P Aᶜ W) (c : Fin P.nT → Fin 6 → Bool) (hM : Mt bits P c)
    (hB : ∀ b, b ∉ A → rB bits P c b = (false, false)) :
    ∀ t (ht : t < P.nT), t ∈ W → c ⟨t, ht⟩ = fun _ => false := by
  induction hW with
  | empty => intro t ht h; simp at h
  | @add S t hS htS htn hreach ih =>
    have key : ∀ hu : t < P.nT, c ⟨t, hu⟩ = fun _ => false := by
      intro hu
      by_contra hne
      have hp := hperf _ hne
      have hlt : ∀ l, lb bits P c t l = bits (c ⟨t, hu⟩) l := by
        intro l; unfold lb; rw [dif_pos hu]
      have hsub : (Finset.range 6).filter (fun l => Reached P Aᶜ S t l) ⊆
          (Finset.range 6).filter (fun l => bits (c ⟨t, hu⟩) l = (false, false)) := by
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨hl.1, ?_⟩
        rcases hl.2 with ⟨b, hbA, h1, h2⟩ | ⟨q, hq, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
        · have := hB b (Finset.mem_compl.mp hbA)
          unfold rB at this
          rw [h1, h2, hlt] at this
          exact this
        · have hm := hM q hq
          rw [lb_of_zero hadd P c S ih _ _ h3, h1, h2, hlt] at hm
          exact hm
        · have hm := hM q hq
          rw [lb_of_zero hadd P c S ih _ _ h3, h1, h2, hlt] at hm
          exact hm.symm
      have := Finset.card_le_card hsub
      omega
    intro u hu huW
    rcases Finset.mem_insert.mp huW with hut | huS
    · subst hut; exact key _
    · exact ih u hu huS

include hadd hperf in
/-- **The circuit.** For `M` peelable from `A`, any targets on the glued edges touching `M` (xor of
    the two ends) and on the boundary legs of `M`-tiles outside `A` are met by a choice that is zero
    off `M`. -/
theorem surj_peel (P : Patch) (hpart : LegsPartition P) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    {A : Finset (Fin P.bnd.length)} {M : Finset ℕ} (hMp : Peelable P A M) :
    ∀ (yI : ℕ × ℕ × ℕ × ℕ → Bool × Bool) (yB : Fin P.bnd.length → Bool × Bool),
    ∃ c : Fin P.nT → Fin 6 → Bool, (∀ t : Fin P.nT, (t : ℕ) ∉ M → c t = fun _ => false) ∧
      (∀ q ∈ P.internal, (q.1 ∈ M ∨ q.2.2.1 ∈ M) →
        bx (lb bits P c q.1 q.2.1) (lb bits P c q.2.2.1 q.2.2.2) = yI q) ∧
      (∀ b, b ∉ A → (P.bnd.get b).1 ∈ M → rB bits P c b = yB b) := by
  classical
  induction hMp with
  | empty =>
    intro yI yB
    refine ⟨fun _ _ => false, fun _ _ => rfl, ?_, ?_⟩
    · intro q _ h; simp at h
    · intro b _ h; simp at h
  | @add S t hS htS htn hreach ih =>
    intro yI yB
    -- the values the new tile must take on its legs that are not reached
    let need : ℕ → Bool × Bool := fun l =>
      if h : ∃ b : Fin P.bnd.length, b ∉ A ∧ (P.bnd.get b).1 = t ∧ (P.bnd.get b).2.1 = l then
        yB (Classical.choose h)
      else if h : ∃ q, q ∈ P.internal ∧ q.1 = t ∧ q.2.1 = l then yI (Classical.choose h)
      else if h : ∃ q, q ∈ P.internal ∧ q.2.2.1 = t ∧ q.2.2.2 = l then yI (Classical.choose h)
      else (false, false)
    let L := (Finset.range 6).filter fun l => ¬ Reached P A S t l
    have hL : L.card ≤ 3 := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range 6)
        (fun l => Reached P A S t l)
      rw [Finset.card_range] at this
      simp only [L]
      omega
    obtain ⟨v, hv⟩ := surj3_of_perfect hadd hperf L (Finset.filter_subset _ _) hL need
    let yI' : ℕ × ℕ × ℕ × ℕ → Bool × Bool := fun q =>
      if q.1 = t ∧ q.2.2.1 ∈ S then bx (yI q) (bits v q.2.1)
      else if q.2.2.1 = t ∧ q.1 ∈ S then bx (yI q) (bits v q.2.2.2)
      else yI q
    obtain ⟨c0, hc0z, hc0I, hc0B⟩ := ih yI' yB
    let c : Fin P.nT → Fin 6 → Bool := fun u => if (u : ℕ) = t then v else c0 u
    have lb_t : ∀ l, lb bits P c t l = bits v l := by
      intro l; unfold lb; rw [dif_pos htn]; simp [c]
    have lb_ne : ∀ u l, u ≠ t → lb bits P c u l = lb bits P c0 u l := by
      intro u l hu
      unfold lb
      split_ifs with h
      · simp [c, hu]
      · rfl
    have lb0_t : ∀ l, lb bits P c0 t l = (false, false) :=
      fun l => lb_of_zero' hadd P c0 S hc0z t l htS
    have lb0_out : ∀ u l, u ∉ S → lb bits P c0 u l = (false, false) :=
      fun u l hu => lb_of_zero' hadd P c0 S hc0z u l hu
    -- a leg of the new tile that is an end of a glued edge going outside `S` is not reached
    have notReached1 : ∀ q ∈ P.internal, q.1 = t → q.2.2.1 ∉ S → ¬ Reached P A S t q.2.1 := by
      intro q hq h1 h3 hr
      rcases hr with ⟨b, _, hb1, hb2⟩ | ⟨q', hq', ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩
      · exact bnd_internal_disj hpart b q hq (Or.inl (by rw [hb1, hb2, h1]))
      · have := internal_unique hpart q q' hq hq' (t, q.2.1) (Or.inl (by rw [h1]))
          (Or.inl (by rw [g1, g2]))
        rw [← this] at g3; exact h3 g3
      · have := internal_unique hpart q q' hq hq' (t, q.2.1) (Or.inl (by rw [h1]))
          (Or.inr (by rw [g1, g2]))
        rw [← this] at g1; exact hloop q hq (h1.trans g1.symm)
    have notReached2 : ∀ q ∈ P.internal, q.2.2.1 = t → q.1 ∉ S → ¬ Reached P A S t q.2.2.2 := by
      intro q hq h1 h3 hr
      rcases hr with ⟨b, _, hb1, hb2⟩ | ⟨q', hq', ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩
      · exact bnd_internal_disj hpart b q hq (Or.inr (by rw [hb1, hb2, h1]))
      · have := internal_unique hpart q q' hq hq' (t, q.2.2.2) (Or.inr (by rw [h1]))
          (Or.inl (by rw [g1, g2]))
        rw [← this] at g1; exact hloop q hq (g1.trans h1.symm)
      · have := internal_unique hpart q q' hq hq' (t, q.2.2.2) (Or.inr (by rw [h1]))
          (Or.inr (by rw [g1, g2]))
        rw [← this] at g3; exact h3 g3
    have need1 : ∀ q ∈ P.internal, q.1 = t → need q.2.1 = yI q := by
      intro q hq h1
      have hb : ¬ ∃ b : Fin P.bnd.length, b ∉ A ∧ (P.bnd.get b).1 = t ∧ (P.bnd.get b).2.1 = q.2.1 := by
        rintro ⟨b, _, hb1, hb2⟩
        exact bnd_internal_disj hpart b q hq (Or.inl (by rw [hb1, hb2, h1]))
      have hex : ∃ q', q' ∈ P.internal ∧ q'.1 = t ∧ q'.2.1 = q.2.1 := ⟨q, hq, h1, rfl⟩
      simp only [need, dif_neg hb, dif_pos hex]
      obtain ⟨hm, e1, e2⟩ := Classical.choose_spec hex
      have := internal_unique hpart q (Classical.choose hex) hq hm (t, q.2.1)
        (Or.inl (by rw [h1])) (Or.inl (by rw [e1, e2]))
      rw [← this]
    have need2 : ∀ q ∈ P.internal, q.2.2.1 = t → need q.2.2.2 = yI q := by
      intro q hq h1
      have hb : ¬ ∃ b : Fin P.bnd.length, b ∉ A ∧ (P.bnd.get b).1 = t ∧
          (P.bnd.get b).2.1 = q.2.2.2 := by
        rintro ⟨b, _, hb1, hb2⟩
        exact bnd_internal_disj hpart b q hq (Or.inr (by rw [hb1, hb2, h1]))
      have hn1 : ¬ ∃ q', q' ∈ P.internal ∧ q'.1 = t ∧ q'.2.1 = q.2.2.2 := by
        rintro ⟨q', hq', g1, g2⟩
        have := internal_unique hpart q q' hq hq' (t, q.2.2.2) (Or.inr (by rw [h1]))
          (Or.inl (by rw [g1, g2]))
        rw [← this] at g1; exact hloop q hq (g1.trans h1.symm)
      have hex : ∃ q', q' ∈ P.internal ∧ q'.2.2.1 = t ∧ q'.2.2.2 = q.2.2.2 := ⟨q, hq, h1, rfl⟩
      simp only [need, dif_neg hb, dif_neg hn1, dif_pos hex]
      obtain ⟨hm, e1, e2⟩ := Classical.choose_spec hex
      have := internal_unique hpart q (Classical.choose hex) hq hm (t, q.2.2.2)
        (Or.inr (by rw [h1])) (Or.inr (by rw [e1, e2]))
      rw [← this]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro u hu
      have hut : (u : ℕ) ≠ t := fun h => hu (h ▸ Finset.mem_insert_self _ _)
      have huS : (u : ℕ) ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
      simp only [c, if_neg hut]
      exact hc0z u huS
    · intro q hq htouch
      by_cases h1 : q.1 = t
      · have h2 : q.2.2.1 ≠ t := fun h => hloop q hq (h1.trans h.symm)
        rw [h1, lb_t, lb_ne _ _ h2]
        by_cases h3 : q.2.2.1 ∈ S
        · have e := hc0I q hq (Or.inr h3)
          simp only [yI', h1, h3, eq_self_iff_true, and_self, true_and, if_true] at e
          rw [lb0_t, bx_zero_left] at e
          rw [e, bx_cancel_l]
        · rw [lb0_out _ _ h3, bx_zero_right]
          have hl : q.2.1 ∈ L := by
            simp only [L, Finset.mem_filter, Finset.mem_range]
            exact ⟨(end1_lt hpart q hq).2, notReached1 q hq h1 h3⟩
          rw [hv _ hl, need1 q hq h1]
      · by_cases h2 : q.2.2.1 = t
        · rw [h2, lb_t, lb_ne _ _ h1]
          by_cases h3 : q.1 ∈ S
          · have e := hc0I q hq (Or.inl h3)
            simp only [yI', h1, h2, h3, false_and, if_false, eq_self_iff_true, and_self, true_and,
              if_true] at e
            rw [lb0_t, bx_zero_right] at e
            rw [e, bx_cancel_r]
          · rw [lb0_out _ _ h3, bx_zero_left]
            have hl : q.2.2.2 ∈ L := by
              simp only [L, Finset.mem_filter, Finset.mem_range]
              exact ⟨(end2_lt hpart q hq).2, notReached2 q hq h2 h3⟩
            rw [hv _ hl, need2 q hq h2]
        · rw [lb_ne _ _ h1, lb_ne _ _ h2]
          have hS' : q.1 ∈ S ∨ q.2.2.1 ∈ S := by
            rcases htouch with h | h
            · exact Or.inl ((Finset.mem_insert.mp h).resolve_left h1)
            · exact Or.inr ((Finset.mem_insert.mp h).resolve_left h2)
          have e := hc0I q hq hS'
          simp only [yI', h1, h2, false_and, if_false] at e
          exact e
    · intro b hbA hbM
      by_cases h1 : (P.bnd.get b).1 = t
      · unfold rB
        rw [h1, lb_t]
        have hnr : ¬ Reached P A S t (P.bnd.get b).2.1 := by
          rintro (⟨b', hb'A, g1, g2⟩ | ⟨q, hq, ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩⟩)
          · have := bnd_unique hpart b b' (h1.trans g1.symm) g2.symm
            rw [← this] at hb'A; exact hbA hb'A
          · exact bnd_internal_disj hpart b q hq (Or.inl (by rw [h1, g1, g2]))
          · exact bnd_internal_disj hpart b q hq (Or.inr (by rw [h1, g1, g2]))
        have hl : (P.bnd.get b).2.1 ∈ L := by
          simp only [L, Finset.mem_filter, Finset.mem_range]
          exact ⟨(bnd_lt hpart b).2, hnr⟩
        rw [hv _ hl]
        have hex : ∃ b' : Fin P.bnd.length, b' ∉ A ∧ (P.bnd.get b').1 = t ∧
            (P.bnd.get b').2.1 = (P.bnd.get b).2.1 := ⟨b, hbA, h1, rfl⟩
        simp only [need, dif_pos hex]
        obtain ⟨_, e1, e2⟩ := Classical.choose_spec hex
        rw [bnd_unique hpart _ b (e1.trans h1.symm) e2]
      · have hS : (P.bnd.get b).1 ∈ S := (Finset.mem_insert.mp hbM).resolve_left h1
        unfold rB
        rw [lb_ne _ _ h1]
        exact hc0B b hbA hS

/-- Constraint map of the tile set `m`, with index-free slots. -/
def G (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (d : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    ({q // q ∈ (slotsI P m).toFinset} → Bool × Bool) × ({b // b ∈ slotsB P A m} → Bool × Bool) :=
  (fun q => bx (lb bits P (ext P m d) q.1.1 q.1.2.1) (lb bits P (ext P m d) q.1.2.2.1 q.1.2.2.2),
   fun b => lb bits P (ext P m d) (P.bnd.get b.1).1 (P.bnd.get b.1).2.1)

/-- The zero of the codomain. -/
def z0 (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ) :
    ({q // q ∈ (slotsI P m).toFinset} → Bool × Bool) × ({b // b ∈ slotsB P A m} → Bool × Bool) :=
  (fun _ => (false, false), fun _ => (false, false))

/-- Componentwise xor on the codomain. -/
def yx {α β : Type} (y z : (α → Bool × Bool) × (β → Bool × Bool)) :
    (α → Bool × Bool) × (β → Bool × Bool) :=
  (fun a => bx (y.1 a) (z.1 a), fun b => bx (y.2 b) (z.2 b))

include hadd in
theorem G_dx (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (d e : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    G (bits := bits) P A m (dx d e) = yx (G (bits := bits) P A m d) (G (bits := bits) P A m e) := by
  simp only [G, yx, ext_dx, lb_cx hadd, bx_four]

theorem tilesIn_lt {P : Patch} {m : Finset ℕ} {t : ℕ} (h : t ∈ tilesIn P m) : t < P.nT := by
  simp only [tilesIn, Finset.mem_filter, Finset.mem_range] at h
  exact h.1

/-- Restriction of a choice to the tiles of `m`. -/
def restr (P : Patch) (m : Finset ℕ) (c : Fin P.nT → Fin 6 → Bool) :
    {t // t ∈ tilesIn P m} → Fin 6 → Bool :=
  fun t => c ⟨t.1, tilesIn_lt t.2⟩

theorem ext_restr (P : Patch) (m : Finset ℕ) (c : Fin P.nT → Fin 6 → Bool)
    (hz : ∀ t : Fin P.nT, (t : ℕ) ∉ m → c t = fun _ => false) : ext P m (restr P m c) = c := by
  funext t
  unfold ext
  split_ifs with h
  · rfl
  · have : (t : ℕ) ∉ m := by
      intro hm; apply h; simp [tilesIn, hm]
    rw [hz t this]

include hadd hperf in
/-- **Generic lower bound (counting form).** -/
theorem card_mul_le (P : Patch) (hpart : LegsPartition P) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    (A : Finset (Fin P.bnd.length)) (M W : Finset ℕ) (hMp : Peelable P A M) (hWp : Peelable P Aᶜ W)
    (hcov : ∀ t < P.nT, t ∈ M ∨ t ∈ W)
    (T : Finset (Fin P.bnd.length → Bool × Bool))
    (hT : ∀ g ∈ T, ∃ c, Mt bits P c ∧ (∀ b, b ∉ A → rB bits P c b = (false, false)) ∧ rB bits P c = g) :
    T.card * 2 ^ cutV P A M ≤ 2 ^ A.card := by
  classical
  -- every relevant choice is zero off `M`
  have hzero : ∀ c, Mt bits P c → (∀ b, b ∉ A → rB bits P c b = (false, false)) →
      ∀ t : Fin P.nT, (t : ℕ) ∉ M → c t = fun _ => false := by
    intro c hc hb t ht
    have hw := (hcov t t.2).resolve_left ht
    exact zero_of_peel hadd hperf P hWp c hc hb t t.2 hw
  -- (1) T injects into the kernel of G
  let K := Finset.univ.filter fun d : {t // t ∈ tilesIn P M} → Fin 6 → Bool =>
    G (bits := bits) P A M d = z0 P A M
  have h1 : T.card ≤ K.card := by
    choose! f hf using hT
    refine Finset.card_le_card_of_injOn (fun g => restr P M (f g)) ?_ ?_
    · intro g hg
      obtain ⟨hc, hb, _⟩ := hf g hg
      have he := ext_restr P M (f g) (hzero _ hc hb)
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [G, z0, he]
      congr 1
      · funext q
        have hq : q.1 ∈ P.internal := by
          have := q.2; simp only [List.mem_toFinset, slotsI, List.mem_filter] at this; exact this.1
        rw [hc q.1 hq, bx_self]
      · funext b
        have hbA : b.1 ∉ A := by have := b.2; simp only [slotsB, Finset.mem_filter] at this; exact this.2.2
        exact hb b.1 hbA
    · intro g1 hg1 g2 hg2 heq
      obtain ⟨hc1, hb1, e1⟩ := hf g1 hg1
      obtain ⟨hc2, hb2, e2⟩ := hf g2 hg2
      have := congrArg (ext P M) heq
      simp only at this
      rw [ext_restr P M _ (hzero _ hc1 hb1), ext_restr P M _ (hzero _ hc2 hb2)] at this
      rw [← e1, ← e2, this]
  -- (2) |K| · |codomain| ≤ |domain|, from surjectivity of G
  have hs : ∀ y, ∃ d, G (bits := bits) P A M d = y := by
    intro y
    obtain ⟨c, hcz, hcI, hcB⟩ := surj_peel hadd hperf P hpart hloop hMp
      (fun q => if h : q ∈ (slotsI P M).toFinset then y.1 ⟨q, h⟩ else (false, false))
      (fun b => if h : b ∈ slotsB P A M then y.2 ⟨b, h⟩ else (false, false))
    refine ⟨restr P M c, ?_⟩
    have he := ext_restr P M c hcz
    simp only [G, he]
    refine Prod.ext (funext fun q => ?_) (funext fun b => ?_)
    · have hq := q.2
      simp only [List.mem_toFinset, slotsI, List.mem_filter] at hq
      have := hcI q.1 hq.1 (by simpa using hq.2)
      show bx (lb bits P c q.1.1 q.1.2.1) (lb bits P c q.1.2.2.1 q.1.2.2.2) = y.1 q
      rw [this]
      simp only [dif_pos q.2]
    · have hb := b.2
      simp only [slotsB, Finset.mem_filter] at hb
      have := hcB b.1 hb.2.2 hb.2.1
      simp only [rB] at this
      show lb bits P c (P.bnd.get b.1).1 (P.bnd.get b.1).2.1 = y.2 b
      rw [this]
      simp only [dif_pos b.2]
  have h2 : K.card * Fintype.card (({q // q ∈ (slotsI P M).toFinset} → Bool × Bool) ×
      ({b // b ∈ slotsB P A M} → Bool × Bool)) ≤
      Fintype.card ({t // t ∈ tilesIn P M} → Fin 6 → Bool) := by
    choose σ hσ using hs
    rw [← Finset.card_univ (α := ({q // q ∈ (slotsI P M).toFinset} → Bool × Bool) ×
      ({b // b ∈ slotsB P A M} → Bool × Bool)), ← Finset.card_product, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => dx p.1 (σ p.2)) (fun _ _ => Finset.mem_univ _) ?_
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
    have k1 := (Finset.mem_filter.mp hp1.1).2
    have k2 := (Finset.mem_filter.mp hp2.1).2
    simp only at heq
    have hG := congrArg (G (bits := bits) P A M) heq
    rw [G_dx hadd, G_dx hadd, k1, k2, hσ, hσ] at hG
    have hy : p1.2 = p2.2 := by
      have e1 : yx (z0 P A M) p1.2 = p1.2 := by
        simp only [yx, z0, bx_zero_left, Prod.mk.eta]
      have e2 : yx (z0 P A M) p2.2 = p2.2 := by
        simp only [yx, z0, bx_zero_left, Prod.mk.eta]
      rw [← e1, ← e2, hG]
    have hk : p1.1 = p2.1 := by
      rw [hy] at heq
      funext x j
      have := congrFun (congrFun heq x) j
      simp only [dx] at this
      revert this
      cases p1.1 x j <;> cases p2.1 x j <;> cases σ p2.2 x j <;> simp
    exact Prod.ext hk hy
  -- (3) sizes
  have hnd : (slotsI P M).Nodup := (internal_nodup hpart).filter _
  have hcod : Fintype.card (({q // q ∈ (slotsI P M).toFinset} → Bool × Bool) ×
      ({b // b ∈ slotsB P A M} → Bool × Bool)) =
      2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      List.toFinset_card_of_nodup hnd, pow_add, pow_mul, pow_mul]
    simp
  have hdom : Fintype.card ({t // t ∈ tilesIn P M} → Fin 6 → Bool) = 2 ^ (6 * (tilesIn P M).card) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, pow_mul]
    simp
  have hid := leg_identity P hpart A M
  rw [hcod, hdom] at h2
  have h3 : T.card * 2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card) ≤
      2 ^ (6 * (tilesIn P M).card) :=
    le_trans (Nat.mul_le_mul_right _ h1) h2
  have hpos : 0 < 2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card) := Nat.two_pow_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc T.card * 2 ^ cutV P A M * 2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card)
      = T.card * 2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card) * 2 ^ cutV P A M := by ring
    _ ≤ 2 ^ (6 * (tilesIn P M).card) * 2 ^ cutV P A M := Nat.mul_le_mul_right _ h3
    _ = 2 ^ A.card * 2 ^ (2 * (slotsI P M).length + 2 * (slotsB P A M).card) := by
      rw [← pow_add, ← pow_add]; congr 1; omega

include hadd hperf in
/-- **Generic lower bound (entropy form).** `cut(A, M) ≤ |A| − log₂ |T|`. -/
theorem cut_le_entropy (P : Patch) (hpart : LegsPartition P) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    (A : Finset (Fin P.bnd.length)) (M W : Finset ℕ) (hMp : Peelable P A M) (hWp : Peelable P Aᶜ W)
    (hcov : ∀ t < P.nT, t ∈ M ∨ t ∈ W)
    (T : Finset (Fin P.bnd.length → Bool × Bool)) (hT0 : T.Nonempty)
    (hT : ∀ g ∈ T, ∃ c, Mt bits P c ∧ (∀ b, b ∉ A → rB bits P c b = (false, false)) ∧ rB bits P c = g) :
    cutV P A M ≤ A.card - Nat.log 2 T.card := by
  have h := card_mul_le hadd hperf P hpart hloop A M W hMp hWp hcov T hT
  have hne : T.card ≠ 0 := (Finset.card_pos.mpr hT0).ne'
  have hl := Nat.pow_log_le_self 2 hne
  have : 2 ^ (Nat.log 2 T.card + cutV P A M) ≤ 2 ^ A.card := by
    rw [pow_add]; exact le_trans (Nat.mul_le_mul_right _ hl) h
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  omega

end generic

end CutBound
end HappyQEC.Tiling
