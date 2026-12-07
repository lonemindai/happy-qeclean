/-
  HappyQEC/Tiling/Partition.lean — every-radius tiling.

  **Structural lemma 5 (the gluing invariant, every radius).** For every `r`, every leg
  `(t, l)` (`t < nT`, `l < 6`) of the radius-`r` patch occurs exactly once among the boundary
  legs and the two ends of the glued edges (`LegsPartition`, a `List.Perm`).

  Proof: induction on `r`.  One layer adds, per ring tile with id `i`, its outer legs (new
  boundary), its leg 0 (edge tiles; glued to an old boundary leg, which thereby leaves the
  boundary), its right radial leg and its leg 1 (glued to the neighbouring ring tiles; the
  cyclic shift `j ↦ j+1 mod m` is a permutation).  Each tile's six legs are accounted for
  once, and the old boundary legs move from `bnd` to glued-edge ends.  Done in `Multiset`.
-/
import HappyQEC.Tiling.Patch
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Group.Multiset

namespace HappyQEC.Tiling

def leg (b : BLeg) : ℕ × ℕ := (b.1, b.2.1)

def ends (q : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ) := [(q.1, q.2.1), (q.2.2.1, q.2.2.2)]

def legsOf (t : ℕ) : List (ℕ × ℕ) := (List.range 6).map fun l => (t, l)

lemma legEnds_eq (P : Patch) : legEnds P = P.bnd.map leg ++ P.internal.flatMap ends := rfl

lemma allLegs_eq (P : Patch) : allLegs P = (List.range P.nT).flatMap legsOf := rfl

/-- `(t, l)` of the edge tiles of a ring, in order. -/
def inFst : List RT → List (ℕ × ℕ)
  | [] => []
  | .V :: xs => inFst xs
  | .E t l :: xs => (t, l) :: inFst xs

/-- `(i, 0)` for the edge tiles of a ring with ids from `i`. -/
def inSnd : ℕ → List RT → List (ℕ × ℕ)
  | _, [] => []
  | i, .V :: xs => inSnd (i + 1) xs
  | i, .E _ _ :: xs => (i, 0) :: inSnd (i + 1) xs

def rightsOf : ℕ → List RT → List (ℕ × ℕ)
  | _, [] => []
  | i, x :: xs => (i, rightLeg x) :: rightsOf (i + 1) xs

def onesOf : ℕ → List RT → List (ℕ × ℕ)
  | _, [] => []
  | i, _ :: xs => (i, 1) :: onesOf (i + 1) xs

def tilesOf : ℕ → List RT → List (ℕ × ℕ)
  | _, [] => []
  | i, _ :: xs => legsOf i ++ tilesOf (i + 1) xs

lemma flatMap_pair_perm {α β : Type} (l : List α) (f g : α → β) :
    (l.flatMap fun a => [f a, g a]).Perm (l.map f ++ l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

lemma inward_ends (i : ℕ) (xs : List RT) :
    (((inwardOf i xs).flatMap ends : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
      (inFst xs : Multiset (ℕ × ℕ)) + (inSnd i xs : Multiset (ℕ × ℕ)) := by
  induction xs generalizing i with
  | nil => simp [inwardOf, inFst, inSnd]
  | cons x xs ih =>
    cases x with
    | V => simpa [inwardOf, inFst, inSnd] using ih (i + 1)
    | E t l =>
      simp only [inwardOf, inFst, inSnd, List.flatMap_cons, ends, List.cons_append,
        List.nil_append, ← Multiset.cons_coe, ih (i + 1), Multiset.cons_add, Multiset.add_cons]
      exact Multiset.cons_swap _ _ _

lemma inFst_ringOf (bs : List BLeg) : inFst (ringOf bs) = bs.map leg := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t, l, k⟩ := b
    by_cases hk : k = 1 <;> simp [ringOf, inFst, hk, ih, leg]

lemma rights_eq (n : ℕ) (xs : List RT) :
    (List.range xs.length).map (fun j => (n + j, rightLeg (xs.getD j .V))) = rightsOf n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, rightsOf, Nat.add_zero, List.getD_cons_zero]
    congr 1
    rw [← ih (n + 1)]
    apply List.map_congr_left
    intro j _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]

lemma ones_eq (n : ℕ) (xs : List RT) :
    (List.range xs.length).map (fun j => (n + j, 1)) = onesOf n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, onesOf, Nat.add_zero]
    congr 1
    rw [← ih (n + 1)]
    apply List.map_congr_left
    intro j _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]

lemma tiles_eq (n : ℕ) (xs : List RT) :
    (List.range xs.length).flatMap (fun j => legsOf (n + j)) = tilesOf n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.flatMap_cons, tilesOf, Nat.add_zero, List.flatMap_map]
    congr 1
    rw [← ih (n + 1)]
    apply List.flatMap_congr
    intro j _
    simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- The cyclic shift `j ↦ (j + 1) % m` permutes `range m`. -/
lemma range_shift_perm (m : ℕ) : ((List.range m).map fun j => (j + 1) % m).Perm (List.range m) := by
  cases m with
  | zero => simp
  | succ k =>
    have h1 : (List.range (k + 1)).map (fun j => (j + 1) % (k + 1)) =
        (List.range k).map (fun j => j + 1) ++ [0] := by
      rw [List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, Nat.mod_self]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, List.range_succ_eq_map]
    exact List.perm_append_comm.trans (List.Perm.refl _)

lemma radial_ends (n : ℕ) (xs : List RT) :
    (((radialOf n xs).flatMap ends : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
      (rightsOf n xs : Multiset (ℕ × ℕ)) + (onesOf n xs : Multiset (ℕ × ℕ)) := by
  have hp := flatMap_pair_perm (List.range xs.length)
    (fun j => (n + j, rightLeg (xs.getD j .V))) (fun j => (n + (j + 1) % xs.length, 1))
  have hs : ((List.range xs.length).map fun j => (n + (j + 1) % xs.length, 1)).Perm
      ((List.range xs.length).map fun j => (n + j, 1)) := by
    have := (range_shift_perm xs.length).map (fun j => (n + j, 1))
    rw [List.map_map] at this
    exact this
  have : (radialOf n xs).flatMap ends =
      (List.range xs.length).flatMap fun j =>
        [(n + j, rightLeg (xs.getD j .V)), (n + (j + 1) % xs.length, 1)] := by
    simp [radialOf, ends, List.flatMap_map]
  rw [this, Multiset.coe_eq_coe.mpr hp, ← Multiset.coe_add, Multiset.coe_eq_coe.mpr hs,
    rights_eq, ones_eq]

/-- Per ring tile: outer legs, inward leg 0, right radial leg and leg 1 are its six legs. -/
lemma ring_tiles (i : ℕ) (xs : List RT) :
    (((outerOf i xs).map leg : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) + (inSnd i xs : Multiset _) +
      (rightsOf i xs : Multiset _) + (onesOf i xs : Multiset _) = (tilesOf i xs : Multiset _) := by
  induction xs generalizing i with
  | nil => simp [outerOf, inSnd, rightsOf, onesOf, tilesOf]
  | cons x xs ih =>
    have hV : ([(i, 2), (i, 3), (i, 4), (i, 5), (i, 0), (i, 1)] : List (ℕ × ℕ)).Perm (legsOf i) := by
      show ([(i, 2), (i, 3), (i, 4), (i, 5)] ++ [(i, 0), (i, 1)]).Perm
        ([(i, 0), (i, 1)] ++ [(i, 2), (i, 3), (i, 4), (i, 5)])
      exact List.perm_append_comm
    have hE : ([(i, 2), (i, 3), (i, 4), (i, 0), (i, 5), (i, 1)] : List (ℕ × ℕ)).Perm (legsOf i) := by
      show ([(i, 2), (i, 3), (i, 4)] ++ (i, 0) :: [(i, 5), (i, 1)]).Perm
        ((i, 0) :: (i, 1) :: [(i, 2), (i, 3), (i, 4), (i, 5)])
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      show ([(i, 2), (i, 3), (i, 4), (i, 5)] ++ (i, 1) :: []).Perm _
      exact List.perm_middle
    have key := ih (i + 1)
    cases x with
    | V =>
      have hV' := Multiset.coe_eq_coe.mpr hV
      simp only [outerOf, outer, inSnd, rightsOf, onesOf, tilesOf, rightLeg, List.map_append,
        List.map_cons, List.map_nil, leg, ← Multiset.coe_add, ← Multiset.cons_coe] at key hV' ⊢
      rw [← key, ← hV']
      simp only [Multiset.cons_add, Multiset.add_cons, Multiset.coe_nil, Multiset.zero_add]
      simp only [Multiset.cons_swap, add_comm, add_left_comm, add_assoc]
    | E t l =>
      have hE' := Multiset.coe_eq_coe.mpr hE
      simp only [outerOf, outer, inSnd, rightsOf, onesOf, tilesOf, rightLeg, List.map_append,
        List.map_cons, List.map_nil, leg, ← Multiset.coe_add, ← Multiset.cons_coe] at key hE' ⊢
      rw [← key, ← hE']
      simp only [Multiset.cons_add, Multiset.add_cons, Multiset.coe_nil, Multiset.zero_add]
      simp only [Multiset.cons_swap, add_comm, add_left_comm, add_assoc]

theorem legsPartition_step (P : Patch) (h : LegsPartition P) : LegsPartition (step P) := by
  unfold LegsPartition at h ⊢
  rw [← Multiset.coe_eq_coe] at h ⊢
  rw [legEnds_eq] at h ⊢
  rw [allLegs_eq] at h ⊢
  have hr : List.range (P.nT + (ringOf P.bnd).length) =
      List.range P.nT ++ (List.range (ringOf P.bnd).length).map (fun x => P.nT + x) :=
    List.range_add
  simp only [step]
  rw [hr]
  simp only [List.flatMap_append, List.flatMap_map]
  have ht := tiles_eq P.nT (ringOf P.bnd)
  simp only [← Multiset.coe_add] at h ⊢
  rw [← h, inward_ends, radial_ends, inFst_ringOf]
  have hx : ((List.range (ringOf P.bnd).length).flatMap fun j => legsOf (P.nT + j)) =
      tilesOf P.nT (ringOf P.bnd) := ht
  rw [hx, ← ring_tiles]
  abel

/-- **Structural lemma 5.** For every radius `r`, the radius-`r` patch is a gluing: each leg
    of each tile is exactly one boundary leg or one end of exactly one glued edge. -/
theorem legsPartition_all (r : ℕ) : LegsPartition (patch r) := by
  induction r with
  | zero => exact legsPartition_0
  | succ r ih => exact legsPartition_step _ ih

end HappyQEC.Tiling
