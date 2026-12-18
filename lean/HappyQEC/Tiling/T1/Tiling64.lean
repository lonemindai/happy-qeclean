/-
  HappyQEC/Tiling/T1/Tiling64.lean — the {6,4} tiling, defined as a presented group (no `patch`).

  **The {6,4} tiling, defined without `patch`.**

  The tiling is described by its *darts* (a dart = one side of one hexagon, read counter-clockwise;
  in the HaPPY network a dart is one tensor leg).  Two moves act on darts:
  * `a` — go to the next side counter-clockwise on the same hexagon;
  * `s` — cross the side to the matching side of the neighbouring hexagon.
  The {6,4} tiling is the map in which going round a hexagon takes 6 `a`-moves (`a⁶ = 1`),
  crossing a side twice comes back (`s² = 1`), and going round a vertex takes 4 `(s·a)`-moves
  (`(s a)⁴ = 1`: four hexagons at every vertex), **and nothing else**: no other closed walk.
  "Nothing else" is simple connectivity, and it is exactly what a group presentation says.
  So the darts are the elements of the group `G64 = ⟨a, s | a⁶, s², (s a)⁴⟩` (the orientation-
  preserving (2,4,6) triangle group), a dart `g` moves to `g·a` and `g·s`; hexagons are the
  cosets `g⟨a⟩`, vertices the cosets `g⟨s a⟩`, edges the cosets `g⟨s⟩`.  The central hexagon is
  `⟨a⟩`.

  The radius-`r` ball `Ball64 r` (as a set of darts): radius 0 is the central hexagon; radius
  `r+1` adds every hexagon that shares a vertex with a hexagon of radius `r`.

  Nothing in this file mentions `patch`, `step`, `ringOf` or any part of the HaPPY recipe.
  Non-degeneracy (`ga` has order exactly 6, `gs` order 2, `gs*ga` order 4, so hexagons have six
  distinct sides and vertices four distinct hexagon corners) is checked through an explicit
  quotient onto permutations of 5 points.
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace HappyQEC.Tiling.T1

/-- The relations: a hexagon has 6 sides, crossing a side twice is no move, a vertex has 4 hexagons. -/
def rels64 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 6, FreeGroup.of 1 ^ 2, (FreeGroup.of 1 * FreeGroup.of 0) ^ 4}

/-- **The darts of the {6,4} tiling.** -/
abbrev G64 := PresentedGroup rels64

/-- Next side counter-clockwise on the same hexagon. -/
def ga : G64 := PresentedGroup.of 0

/-- Cross the side to the neighbouring hexagon. -/
def gs : G64 := PresentedGroup.of 1

theorem ga6 : ga ^ 6 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels64) (x := FreeGroup.of 0 ^ 6) (by simp [rels64])
  rw [map_pow] at h; exact h

theorem gs2 : gs ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels64) (x := FreeGroup.of 1 ^ 2) (by simp [rels64])
  rw [map_pow] at h; exact h

theorem gsa4 : (gs * ga) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels64)
    (x := (FreeGroup.of 1 * FreeGroup.of 0) ^ 4) (by simp [rels64])
  rw [map_pow, map_mul] at h; exact h

/-- Darts in the same hexagon. -/
def SameHex (g h : G64) : Prop := ∃ j : ℕ, h = g * ga ^ j

/-- Darts at the same vertex. -/
def SameVertex (g h : G64) : Prop := ∃ i : ℕ, h = g * (gs * ga) ^ i

/-- **The radius-`r` ball of the {6,4} tiling**, as the set of darts of its hexagons:
    radius 0 is the central hexagon `⟨a⟩`; radius `r+1` adds every hexagon that shares a vertex
    with a hexagon of radius `r` (dart `h` of the ball, `h·(s a)^i` a dart at the same vertex,
    `·a^j` every dart of that dart's hexagon). -/
def Ball64 : ℕ → Set G64
  | 0 => {g | ∃ j : ℕ, g = ga ^ j}
  | r + 1 => {g | ∃ h ∈ Ball64 r, ∃ i j : ℕ, g = h * (gs * ga) ^ i * ga ^ j}

/-- **Connected.** Every dart is reached from the central dart `1` by the moves `a`, `s`. -/
theorem connected64 : Subgroup.closure ({ga, gs} : Set G64) = ⊤ := by
  have h : ({ga, gs} : Set G64) = Set.range (PresentedGroup.of (rels := rels64)) := by
    ext g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, ga, gs]
    tauto
  rw [h]; exact PresentedGroup.closure_range_of rels64

/-- **Simply connected.** A walk of moves `a`, `s` (a word `w`) comes back to its starting dart
    exactly when `w` is a product of conjugates of the three relators: going round one hexagon,
    crossing one side twice, going round one vertex.  Every closed walk contracts across
    hexagons, sides and vertices; there are no other loops. -/
theorem simplyConnected64 (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk rels64 w = 1 ↔ w ∈ Subgroup.normalClosure rels64 :=
  PresentedGroup.mk_eq_one_iff

/-! ## Group identities used by the comparison -/

theorem gs_inv : gs⁻¹ = gs := by
  have h : gs * gs = 1 := by rw [← pow_two]; exact gs2
  exact inv_eq_of_mul_eq_one_right h

theorem gs_mul_gs : gs * gs = 1 := by rw [← pow_two]; exact gs2

theorem ga5 : ga ^ 5 = ga⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]; exact ga6

theorem ga_pow_mod (n : ℕ) : ga ^ (n % 6) = ga ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, ga6, one_pow, one_mul]

theorem gsa_pow_mod (n : ℕ) : (gs * ga) ^ (n % 4) = (gs * ga) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, gsa4, one_pow, one_mul]

/-- `a s a s a s a = s` (from `(s a)⁴ = 1`). -/
theorem key1 : ga * gs * ga * gs * ga * gs * ga = gs := by
  have h : gs * (ga * gs * ga * gs * ga * gs * ga) = 1 := by
    rw [← gsa4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have := eq_inv_of_mul_eq_one_right h
  rw [this, gs_inv]

/-- Radial edge at a one-tile vertex: `a s a = s a⁵ s a⁻¹ s`. -/
theorem idV : ga * gs * ga = gs * ga ^ 5 * gs * ga⁻¹ * gs := by
  rw [ga5]
  have h : (ga * gs * ga) * (gs * ga * gs * ga) = gs := by
    rw [show (ga * gs * ga) * (gs * ga * gs * ga) = ga * gs * ga * gs * ga * gs * ga by
      simp only [mul_assoc]]
    exact key1
  rw [← mul_inv_eq_of_eq_mul h.symm]
  simp only [mul_inv_rev, gs_inv, mul_assoc]

/-- Radial edge at a two-tile vertex: `a s a s a = s a⁵ s`. -/
theorem idE : ga * gs * ga * gs * ga = gs * ga ^ 5 * gs := by
  rw [ga5]
  have h : (ga * gs * ga * gs * ga) * (gs * ga) = gs := by
    rw [show (ga * gs * ga * gs * ga) * (gs * ga) = ga * gs * ga * gs * ga * gs * ga by
      simp only [mul_assoc]]
    exact key1
  have h2 := mul_inv_eq_of_eq_mul h.symm
  rw [← h2]
  simp only [mul_inv_rev, gs_inv, mul_assoc]

/-- A vertex tile: `s a⁵ s a⁻¹ = a (s a)² a⁵`. -/
theorem idVt : gs * ga ^ 5 * gs * ga⁻¹ = ga * (gs * ga) ^ 2 * ga ^ 5 := by
  rw [ga5]
  have h := idV
  rw [ga5] at h
  -- from `a s a = s a⁻¹ s a⁻¹ s`: `s a⁻¹ s a⁻¹ = a s a s`
  have h2 : gs * ga⁻¹ * gs * ga⁻¹ = ga * gs * ga * gs := by
    rw [h]; simp only [mul_assoc, gs_mul_gs, mul_one]
  rw [h2]
  simp only [pow_two, mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one]

/-! ## Non-degeneracy: an explicit quotient onto permutations of 5 points -/

/-- `a ↦ (0 1)(2 3 4)` (order 6). -/
def pa : Equiv.Perm (Fin 5) := ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩

/-- `s ↦ (1 2)(3 4)` (order 2). -/
def ps : Equiv.Perm (Fin 5) := ⟨![0, 2, 1, 4, 3], ![0, 2, 1, 4, 3], by decide, by decide⟩

def pgen : Fin 2 → Equiv.Perm (Fin 5) := ![pa, ps]

theorem prels : ∀ r ∈ rels64, FreeGroup.lift pgen r = 1 := by
  intro r hr
  simp only [rels64, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl <;> simp only [map_pow, map_mul, FreeGroup.lift_apply_of] <;> decide +kernel

/-- The quotient map `G64 → Perm (Fin 5)`. -/
def toPerm5 : G64 →* Equiv.Perm (Fin 5) := PresentedGroup.toGroup prels

theorem toPerm5_ga : toPerm5 ga = pa := (PresentedGroup.toGroup.of prels (x := 0)).trans rfl
theorem toPerm5_gs : toPerm5 gs = ps := (PresentedGroup.toGroup.of prels (x := 1)).trans rfl

/-- **Non-degeneracy.** The six sides of a hexagon are distinct darts, the four corners at a
    vertex are distinct darts, and crossing a side is a real move. -/
theorem nondegenerate :
    (∀ k : ℕ, 0 < k → k < 6 → ga ^ k ≠ 1) ∧ gs ≠ 1 ∧
    (∀ k : ℕ, 0 < k → k < 4 → (gs * ga) ^ k ≠ 1) := by
  refine ⟨fun k h0 h6 h => ?_, fun h => ?_, fun k h0 h4 h => ?_⟩
  · have h' := congrArg toPerm5 h
    rw [map_pow, toPerm5_ga, map_one] at h'
    interval_cases k <;> revert h' <;> decide +kernel
  · have h' := congrArg toPerm5 h
    rw [toPerm5_gs, map_one] at h'
    revert h'; decide +kernel
  · have h' := congrArg toPerm5 h
    rw [map_pow, map_mul, toPerm5_ga, toPerm5_gs, map_one] at h'
    interval_cases k <;> revert h' <;> decide +kernel

end HappyQEC.Tiling.T1
