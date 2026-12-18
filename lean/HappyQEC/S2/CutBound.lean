/-
  HappyQEC/S2/CutBound.lean — HaPPY RT for every radius, stage S2.

  **Entropy ≤ every cut, generic form (GF(2) counting, no state, no von Neumann entropy).**

  Data, exactly as in Statement.lean but with the tile tensor abstracted: a map
  `bits : (Fin 6 → Bool) → ℕ → Bool × Bool` (X bit, Z bit on leg `l` of the product of the chosen
  generators).  A choice `c` gives every tile a generator subset; it is *matched* if the bits agree
  on both ends of every glued edge; its boundary restriction is `rB`.

  Hypotheses (plain words):
  * (T1) `bits` is GF(2)-linear in the choice (xor of choices ↦ xor of bits);
  * (T2) perfectness: a nonzero choice has nonzero bits on at least 4 of the legs 0..5;
  * (P1) the patch is a gluing (`LegsPartition`: every leg is one boundary leg or one end of one
         glued edge);
  * (P2) every tile is glued to at most 3 tiles with a smaller id (`earlierCount ≤ 3`);
  * (P3) no glued edge joins a tile to itself.

  Theorem `card_ge`: for every boundary set `A` and every tile set `m`, any finite set `T` that
  contains the boundary restriction of every matched choice supported in `A` has at least
  `2 ^ (|A| − cutV A m)` elements.

  Proof.  Choices that vanish off `m` form a GF(2) space of dimension `6|m ∩ tiles|`; being matched
  and supported in `A` imposes 2 bits per glued edge touching `m` and per boundary leg of an
  `m`-tile outside `A`.  The leg count `6|m| + cut = 2·#constraints + |A|` (from P1) makes the
  solution space have at least `2^(|A| − cut)` elements (pigeonhole on the constraint map, then
  translate a fibre to the kernel by xor).  The boundary restriction is injective on matched
  choices: a matched choice with zero boundary vanishes, by peeling tiles from the largest id
  down (P2, P3: every tile has ≥ 3 legs that are boundary legs or glued to larger ids; T2).
-/
import HappyQEC.Tiling.Order
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace CutBound

/-- Componentwise xor of (X bit, Z bit). -/
def bx (a b : Bool × Bool) : Bool × Bool := (xor a.1 b.1, xor a.2 b.2)

theorem bx_self (a : Bool × Bool) : bx a a = (false, false) := by
  obtain ⟨x, z⟩ := a; cases x <;> cases z <;> rfl

theorem bx_swap : ∀ a1 a2 b1 b2 : Bool × Bool, bx a1 a2 = bx b1 b2 → bx a1 b1 = bx a2 b2 := by
  decide

/-- Cut value, verbatim the definition `cutValue` of Statement.lean (which does not depend on the
    tile tensor); `cutValue = cutV` is `rfl` (CutBoundPatch.lean). -/
def cutV (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ) : ℕ :=
  (P.internal.filter fun q => decide (q.1 ∈ m) != decide (q.2.2.1 ∈ m)).length +
  (Finset.univ.filter fun b : Fin P.bnd.length => decide ((P.bnd.get b).1 ∈ m) != decide (b ∈ A)).card

/-! ## Leg counting -/

theorem countP_allLegs (m : Finset ℕ) : ∀ n : ℕ,
    (((List.range n).flatMap fun t => (List.range 6).map fun l => (t, l)).countP
      fun x => decide (x.1 ∈ m)) = 6 * ((Finset.range n).filter (· ∈ m)).card
  | 0 => by simp
  | n + 1 => by
    have hr : List.range (n + 1) = List.range n ++ [n] := by rw [List.range_succ]
    rw [hr, List.flatMap_append, List.countP_append, countP_allLegs m n,
      Finset.range_add_one, Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter (· ∈ m) := by simp
    have h6 : (([n] : List ℕ).flatMap fun t => (List.range 6).map fun l => (t, l)).countP
        (fun x => decide (x.1 ∈ m)) = if n ∈ m then 6 else 0 := by
      by_cases h : n ∈ m <;> simp [h, List.countP_map, Function.comp_def]
    rw [h6]
    by_cases h : n ∈ m
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hn]; ring
    · rw [if_neg h, if_neg h, Nat.add_zero]

theorem countP_ends_add_cut (m : Finset ℕ) (I : List (ℕ × ℕ × ℕ × ℕ)) :
    (I.flatMap fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]).countP (fun x => decide (x.1 ∈ m)) +
      (I.filter fun q => decide (q.1 ∈ m) != decide (q.2.2.1 ∈ m)).length =
    2 * (I.filter fun q => decide (q.1 ∈ m) || decide (q.2.2.1 ∈ m)).length := by
  induction I with
  | nil => simp
  | cons q I ih =>
    rw [List.flatMap_cons, List.countP_append]
    by_cases h1 : q.1 ∈ m <;> by_cases h2 : q.2.2.1 ∈ m <;>
      simp [h1, h2, List.filter_cons, List.countP_cons] at ih ⊢ <;> omega

theorem sum_ite_countP {α : Type} (l : List α) (q : α → Prop) [DecidablePred q] :
    (l.map fun a => if q a then 1 else 0).sum = l.countP (fun a => decide (q a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : q a <;> simp [h, add_comm]

theorem card_filter_get {α : Type} (l : List α) (q : α → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : Fin l.length => q (l.get i)).card =
      l.countP (fun a => decide (q a)) := by
  rw [Finset.card_filter, ← sum_ite_countP, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [List.get_eq_getElem]

theorem bnd_identity {n : ℕ} (tile : Fin n → ℕ) (m : Finset ℕ) (A : Finset (Fin n)) :
    (Finset.univ.filter fun b => tile b ∈ m).card +
      (Finset.univ.filter fun b => decide (tile b ∈ m) != decide (b ∈ A)).card =
    2 * (Finset.univ.filter fun b => tile b ∈ m ∧ b ∉ A).card + A.card := by
  have hA : A.card = (Finset.univ.filter fun b => b ∈ A).card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hA]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h1 : tile b ∈ m <;> by_cases h2 : b ∈ A <;> simp [h1, h2]

/-- Tiles of the patch in `m`. -/
def tilesIn (P : Patch) (m : Finset ℕ) : Finset ℕ := (Finset.range P.nT).filter (· ∈ m)

/-- Glued edges touching `m` (constraint slots). -/
def slotsI (P : Patch) (m : Finset ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  P.internal.filter fun q => decide (q.1 ∈ m) || decide (q.2.2.1 ∈ m)

/-- Boundary legs of `m`-tiles outside `A` (constraint slots). -/
def slotsB (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ) : Finset (Fin P.bnd.length) :=
  Finset.univ.filter fun b => (P.bnd.get b).1 ∈ m ∧ b ∉ A

/-- **The leg count.** `6·|m ∩ tiles| + cut = 2·(#constraint slots) + |A|`. -/
theorem leg_identity (P : Patch) (hpart : LegsPartition P) (A : Finset (Fin P.bnd.length))
    (m : Finset ℕ) :
    6 * (tilesIn P m).card + cutV P A m = 2 * ((slotsI P m).length + (slotsB P A m).card) + A.card := by
  have hperm := hpart.countP_eq (fun x : ℕ × ℕ => decide (x.1 ∈ m))
  have h1 : (allLegs P).countP (fun x : ℕ × ℕ => decide (x.1 ∈ m)) = 6 * (tilesIn P m).card :=
    countP_allLegs m P.nT
  have h2 : (legEnds P).countP (fun x : ℕ × ℕ => decide (x.1 ∈ m)) =
      P.bnd.countP (fun b => decide (b.1 ∈ m)) +
      (P.internal.flatMap fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]).countP
        (fun x => decide (x.1 ∈ m)) := by
    simp only [legEnds, List.countP_append, List.countP_map, Function.comp_def]
  have h3 := countP_ends_add_cut m P.internal
  have h4 := card_filter_get P.bnd (fun b => b.1 ∈ m)
  have h5 := bnd_identity (fun b : Fin P.bnd.length => (P.bnd.get b).1) m A
  simp only [cutV, slotsI, slotsB]
  omega

/-! ## The generic theorem -/

section generic

variable (bits : (Fin 6 → Bool) → ℕ → Bool × Bool)

/-- Bits on leg `l` of tile `t` under the choice `c` (cf. `legBits`). -/
def lb (P : Patch) (c : Fin P.nT → Fin 6 → Bool) (t l : ℕ) : Bool × Bool :=
  if h : t < P.nT then bits (c ⟨t, h⟩) l else (false, false)

/-- Matched choice (cf. `Matched`). -/
def Mt (P : Patch) (c : Fin P.nT → Fin 6 → Bool) : Prop :=
  ∀ q ∈ P.internal, lb bits P c q.1 q.2.1 = lb bits P c q.2.2.1 q.2.2.2

/-- Boundary restriction (cf. `restrictB`). -/
def rB (P : Patch) (c : Fin P.nT → Fin 6 → Bool) : Fin P.bnd.length → Bool × Bool :=
  fun b => lb bits P c (P.bnd.get b).1 (P.bnd.get b).2.1

/-- Pointwise xor of two choices. -/
def cx {n : ℕ} (c d : Fin n → Fin 6 → Bool) : Fin n → Fin 6 → Bool :=
  fun t j => xor (c t j) (d t j)

variable {bits}
variable (hadd : ∀ (v w : Fin 6 → Bool) (l : ℕ),
  bits (fun j => xor (v j) (w j)) l = bx (bits v l) (bits w l))
include hadd

theorem bits_zero (l : ℕ) : bits (fun _ => false) l = (false, false) := by
  have h := hadd (fun _ => false) (fun _ => false) l
  simp only [Bool.xor_false] at h
  rw [h, bx_self]

theorem lb_cx (P : Patch) (c d : Fin P.nT → Fin 6 → Bool) (t l : ℕ) :
    lb bits P (cx c d) t l = bx (lb bits P c t l) (lb bits P d t l) := by
  unfold lb
  split_ifs with h
  · exact hadd _ _ l
  · rfl

theorem lb_zero (P : Patch) (t l : ℕ) : lb bits P (fun _ _ => false) t l = (false, false) := by
  unfold lb
  split_ifs with h
  · exact bits_zero hadd l
  · rfl

theorem Mt_cx (P : Patch) (c d : Fin P.nT → Fin 6 → Bool) (hc : Mt bits P c) (hd : Mt bits P d) :
    Mt bits P (cx c d) := by
  intro q hq
  rw [lb_cx hadd, lb_cx hadd, hc q hq, hd q hq]

theorem rB_cx (P : Patch) (c d : Fin P.nT → Fin 6 → Bool) (b : Fin P.bnd.length) :
    rB bits P (cx c d) b = bx (rB bits P c b) (rB bits P d b) := lb_cx hadd P c d _ _

variable (hperf : ∀ v : Fin 6 → Bool, v ≠ (fun _ => false) →
  ((Finset.range 6).filter fun l => bits v l = (false, false)).card ≤ 2)
include hperf

/-- **Injectivity of the boundary restriction.** A matched choice whose boundary restriction is
    zero is zero on every tile (peeling from the largest tile id down). -/
theorem eq_zero_of_bdy (P : Patch) (hpart : LegsPartition P)
    (hord : ∀ t < P.nT, earlierCount P t ≤ 3) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    (c : Fin P.nT → Fin 6 → Bool) (hM : Mt bits P c)
    (hB : ∀ b, rB bits P c b = (false, false)) : ∀ t, c t = fun _ => false := by
  have key : ∀ n, ∀ t (ht : t < P.nT), P.nT - t = n → c ⟨t, ht⟩ = fun _ => false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t ht hn
    have hup : ∀ u l, t < u → lb bits P c u l = (false, false) := by
      intro u l hu
      unfold lb
      split_ifs with h
      · rw [ih (P.nT - u) (by omega) u h rfl]; exact bits_zero hadd l
      · rfl
    have hlt : ∀ l, lb bits P c t l = bits (c ⟨t, ht⟩) l := by
      intro l; unfold lb; rw [dif_pos ht]
    by_contra hne
    have hp := hperf _ hne
    have hsub : (Finset.range 6).filter (fun l => ¬ bits (c ⟨t, ht⟩) l = (false, false)) ⊆
        ((P.internal.filter (earlier t)).toFinset).image
          (fun q => if q.1 = t then q.2.1 else q.2.2.2) := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_range] at hl
      obtain ⟨hl6, hlz⟩ := hl
      have hmem : (t, l) ∈ legEnds P := by
        rw [hpart.mem_iff]
        simp only [allLegs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
        exact ⟨t, ht, l, hl6, rfl, rfl⟩
      unfold legEnds at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exfalso
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hbe⟩ := hmem
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
        have h1 := hB i
        simp only [rB, hi] at h1
        simp only [Prod.mk.injEq] at hbe
        rw [hbe.1, hbe.2, hlt] at h1
        exact hlz h1
      · rw [List.mem_flatMap] at hmem
        obtain ⟨q, hq, hqe⟩ := hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hqe
        have hm := hM q hq
        rcases hqe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu : q.2.2.1 < t := by
            rcases Nat.lt_trichotomy q.2.2.1 t with h | h | h
            · exact h
            · exact absurd (h1.symm.trans h.symm) (hloop q hq)
            · exfalso
              rw [hup _ _ h, ← h1, ← h2, hlt] at hm
              exact hlz hm
          refine Finset.mem_image.mpr ⟨q, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hq, ?_⟩
            simp [earlier, ← h1, hu]
          · simp [← h1, h2]
        · have hu : q.1 < t := by
            rcases Nat.lt_trichotomy q.1 t with h | h | h
            · exact h
            · exact absurd (h.trans h1) (hloop q hq)
            · exfalso
              rw [hup _ _ h, ← h1, ← h2, hlt] at hm
              exact hlz hm.symm
          refine Finset.mem_image.mpr ⟨q, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hq, ?_⟩
            simp [earlier, ← h1, hu]
          · simp [Nat.ne_of_lt hu, h2]
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_image_le (s := (P.internal.filter (earlier t)).toFinset)
      (f := fun q => if q.1 = t then q.2.1 else q.2.2.2)
    have hc3 := List.toFinset_card_le (P.internal.filter (earlier t))
    have hc4 : (P.internal.filter (earlier t)).length ≤ 3 := by
      have := hord t ht
      unfold earlierCount at this
      rwa [List.countP_eq_length_filter] at this
    have hc5 := Finset.card_filter_add_card_filter_not (s := Finset.range 6)
      (fun l => bits (c ⟨t, ht⟩) l = (false, false))
    rw [Finset.card_range] at hc5
    omega
  intro t
  exact key _ t.1 t.2 rfl

/-- Choices vanishing off `m`, as functions on the tiles in `m`, extended by zero. -/
def ext (P : Patch) (m : Finset ℕ) (d : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    Fin P.nT → Fin 6 → Bool :=
  fun t => if h : (t : ℕ) ∈ tilesIn P m then d ⟨t, h⟩ else fun _ => false

omit hadd hperf in
theorem ext_apply_in (P : Patch) (m : Finset ℕ) (d : {t // t ∈ tilesIn P m} → Fin 6 → Bool)
    {t : ℕ} (h : t ∈ tilesIn P m) (ht : t < P.nT) : ext P m d ⟨t, ht⟩ = d ⟨t, h⟩ :=
  dif_pos h

omit hperf in
theorem lb_ext_out (P : Patch) (m : Finset ℕ) (d : {t // t ∈ tilesIn P m} → Fin 6 → Bool)
    {t : ℕ} (l : ℕ) (ht : t ∉ m) : lb bits P (ext P m d) t l = (false, false) := by
  unfold lb
  split_ifs with h
  · have hn : t ∉ tilesIn P m := by simp [tilesIn, ht]
    have : ext P m d ⟨t, h⟩ = fun _ => false := dif_neg hn
    rw [this]
    exact bits_zero hadd l
  · rfl

/-- Pointwise xor of two `m`-choices. -/
def dx {P : Patch} {m : Finset ℕ} (d e : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    {t // t ∈ tilesIn P m} → Fin 6 → Bool :=
  fun t j => xor (d t j) (e t j)

omit hadd hperf in
theorem ext_dx (P : Patch) (m : Finset ℕ) (d e : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    ext P m (dx d e) = cx (ext P m d) (ext P m e) := by
  funext t j
  by_cases h : (t : ℕ) ∈ tilesIn P m <;> simp [ext, dx, cx, h]

/-- The constraint map: per glued edge touching `m`, the xor of the bits at its two ends; per
    boundary leg of an `m`-tile outside `A`, its bits. -/
def F (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (d : {t // t ∈ tilesIn P m} → Fin 6 → Bool) :
    (Fin (slotsI P m).length → Bool × Bool) × ({b // b ∈ slotsB P A m} → Bool × Bool) :=
  (fun i => bx (lb bits P (ext P m d) ((slotsI P m).get i).1 ((slotsI P m).get i).2.1)
               (lb bits P (ext P m d) ((slotsI P m).get i).2.2.1 ((slotsI P m).get i).2.2.2),
   fun b => lb bits P (ext P m d) (P.bnd.get b.1).1 (P.bnd.get b.1).2.1)

omit hperf in
/-- Two `m`-choices with the same constraint values differ by a matched choice supported in `A`. -/
theorem fibre_matched (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (d e : {t // t ∈ tilesIn P m} → Fin 6 → Bool)
    (hF : F (bits := bits) P A m d = F (bits := bits) P A m e) :
    Mt bits P (ext P m (dx d e)) ∧
      ∀ b, b ∉ A → rB bits P (ext P m (dx d e)) b = (false, false) := by
  have hI := congrArg Prod.fst hF
  have hB := congrArg Prod.snd hF
  refine ⟨fun q hq => ?_, fun b hb => ?_⟩
  · by_cases hq' : q.1 ∈ m ∨ q.2.2.1 ∈ m
    · have hqs : q ∈ slotsI P m := by
        rw [slotsI, List.mem_filter]
        refine ⟨hq, ?_⟩
        rcases hq' with h | h <;> simp [h]
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hqs
      have := congrFun hI i
      simp only [F, hi] at this
      rw [ext_dx, lb_cx hadd, lb_cx hadd]
      exact bx_swap _ _ _ _ this
    · push_neg at hq'
      rw [lb_ext_out hadd _ _ _ _ hq'.1, lb_ext_out hadd _ _ _ _ hq'.2]
  · by_cases hbm : (P.bnd.get b).1 ∈ m
    · have hs : b ∈ slotsB P A m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm, hb⟩
      have := congrFun hB ⟨b, hs⟩
      simp only [F] at this
      simp only [rB]
      rw [ext_dx, lb_cx hadd, this, bx_self]
    · simp only [rB]
      exact lb_ext_out hadd _ _ _ _ hbm

omit hadd hperf in
theorem pow_bound (a b k M : ℕ) (h : 2 * a + 2 * b + k ≤ 6 * M) :
    4 ^ a * 4 ^ b * 2 ^ k ≤ 64 ^ M := by
  have e1 : (4 : ℕ) ^ a * 4 ^ b * 2 ^ k = 2 ^ (2 * a + 2 * b + k) := by
    rw [pow_add, pow_add, pow_mul, pow_mul]; norm_num
  have e2 : (64 : ℕ) ^ M = 2 ^ (6 * M) := by rw [pow_mul]; norm_num
  rw [e1, e2]
  exact Nat.pow_le_pow_right (by norm_num) h

/-- **Generic S2 theorem (counting form).** -/
theorem card_ge (P : Patch) (hpart : LegsPartition P)
    (hord : ∀ t < P.nT, earlierCount P t ≤ 3) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (T : Finset (Fin P.bnd.length → Bool × Bool))
    (hT : ∀ c, Mt bits P c → (∀ b, b ∉ A → rB bits P c b = (false, false)) → rB bits P c ∈ T) :
    2 ^ (A.card - cutV P A m) ≤ T.card := by
  by_cases hcut : A.card ≤ cutV P A m
  · rw [Nat.sub_eq_zero_of_le hcut, pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
      Finset.card_pos]
    refine ⟨_, hT (fun _ _ => false) (fun q _ => by rw [lb_zero hadd, lb_zero hadd])
      (fun b _ => lb_zero hadd _ _ _)⟩
  · have hid := leg_identity P hpart A m
    have hcard : Fintype.card ((Fin (slotsI P m).length → Bool × Bool) ×
          ({b // b ∈ slotsB P A m} → Bool × Bool)) * 2 ^ (A.card - cutV P A m) ≤
        Fintype.card ({t // t ∈ tilesIn P m} → Fin 6 → Bool) := by
      have hα : Fintype.card ({t // t ∈ tilesIn P m} → Fin 6 → Bool) = 64 ^ (tilesIn P m).card := by
        simp
      have hβ : Fintype.card ((Fin (slotsI P m).length → Bool × Bool) ×
          ({b // b ∈ slotsB P A m} → Bool × Bool)) =
          4 ^ (slotsI P m).length * 4 ^ (slotsB P A m).card := by
        simp
      rw [hα, hβ]
      exact pow_bound (slotsI P m).length (slotsB P A m).card (A.card - cutV P A m)
        (tilesIn P m).card (by omega)
    obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (F (bits := bits) P A m) hcard
    have hne : (Finset.univ.filter fun x => F (bits := bits) P A m x = y).Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le (Nat.two_pow_pos _) hy
    obtain ⟨d0, hd0⟩ := hne
    rw [Finset.mem_filter] at hd0
    refine le_trans hy (Finset.card_le_card_of_injOn (fun d => rB bits P (ext P m (dx d d0))) ?_ ?_)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      have hm := fibre_matched hadd P A m d d0 (hd.2.trans hd0.2.symm)
      exact hT _ hm.1 hm.2
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
      have m1 := fibre_matched hadd P A m d1 d0 (hd1.2.trans hd0.2.symm)
      have m2 := fibre_matched hadd P A m d2 d0 (hd2.2.trans hd0.2.symm)
      have hz := eq_zero_of_bdy hadd hperf P hpart hord hloop
        (cx (ext P m (dx d1 d0)) (ext P m (dx d2 d0))) (Mt_cx hadd P _ _ m1.1 m2.1)
        (fun b => by rw [rB_cx hadd]; simp only at heq; rw [heq, bx_self])
      funext x j
      obtain ⟨t, ht⟩ := x
      have htlt : t < P.nT := by
        have := ht; simp only [tilesIn, Finset.mem_filter, Finset.mem_range] at this; exact this.1
      have e := congrFun (hz ⟨t, htlt⟩) j
      change xor (ext P m (dx d1 d0) ⟨t, htlt⟩ j) (ext P m (dx d2 d0) ⟨t, htlt⟩ j) = false at e
      rw [ext_apply_in _ _ _ ht htlt, ext_apply_in _ _ _ ht htlt] at e
      change xor (xor (d1 ⟨t, ht⟩ j) (d0 ⟨t, ht⟩ j)) (xor (d2 ⟨t, ht⟩ j) (d0 ⟨t, ht⟩ j)) = false at e
      revert e
      cases d1 ⟨t, ht⟩ j <;> cases d2 ⟨t, ht⟩ j <;> cases d0 ⟨t, ht⟩ j <;> decide

/-- **Generic S2 theorem (entropy form).** `|A| − log₂ |T| ≤ cutV A m`. -/
theorem entropy_le_cut (P : Patch) (hpart : LegsPartition P)
    (hord : ∀ t < P.nT, earlierCount P t ≤ 3) (hloop : ∀ q ∈ P.internal, q.1 ≠ q.2.2.1)
    (A : Finset (Fin P.bnd.length)) (m : Finset ℕ)
    (T : Finset (Fin P.bnd.length → Bool × Bool))
    (hT : ∀ c, Mt bits P c → (∀ b, b ∉ A → rB bits P c b = (false, false)) → rB bits P c ∈ T) :
    A.card - Nat.log 2 T.card ≤ cutV P A m := by
  have h := card_ge hadd hperf P hpart hord hloop A m T hT
  have := Nat.le_log_of_pow_le (by norm_num) h
  omega

end generic

/-! ## The patch hypotheses (P1–P3) for every radius -/

theorem bLen_ge_six (r : ℕ) : 6 ≤ bLen r := by
  induction r with
  | zero => decide
  | succ r ih => simp only [bLen, counts] at ih ⊢; omega

/-- (P3) for every radius: no glued edge of `patch r` joins a tile to itself. -/
theorem noLoop_patch (r : ℕ) : ∀ q ∈ (patch r).internal, q.1 ≠ q.2.2.1 := by
  induction r with
  | zero => simp [patch, centre]
  | succ r ih =>
    intro q hq
    have hok := tilesOK_patch r
    have hlen : 2 ≤ (ringOf (patch r).bnd).length := by
      rw [ringOf_length, (patch_counts r).1]; have := bLen_ge_six r; omega
    change q ∈ (step (patch r)).internal at hq
    simp only [step, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact ih q hq
    · obtain ⟨h1, -, h3⟩ := mem_inwardOf hq
      obtain ⟨b, hbm, hbe⟩ := inFst_ringOf_mem h3
      have := hok.1 b hbm
      simp only at hbe
      omega
    · simp only [radialOf, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      simp only
      rcases Nat.lt_or_ge (j + 1) (ringOf (patch r).bnd).length with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show j + 1 = (ringOf (patch r).bnd).length by omega, Nat.mod_self]; omega

end CutBound
end HappyQEC.Tiling
