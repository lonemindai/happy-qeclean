/-
  HappyQEC/Tiling/Patch.lean — every-radius tiling.

  A symbolic definition, for every radius `r`, of the HaPPY hexagon network of
  arXiv:1503.06237 Fig. 4a: the {6,4} tiling (hexagons, four at every vertex), built layer by
  layer from one central hexagon; layer `r+1` is every hexagon that shares a vertex with the
  radius-`r` patch.  One tensor leg per hexagon edge, legs `0..5` in counter-clockwise order.

  The patch is stored by its legs only:
  * `nT`        tiles `0 .. nT-1`;
  * `internal`  glued leg pairs `(t₁, l₁, t₂, l₂)` (a hexagon edge shared by two tiles);
  * `bnd`       the boundary legs in counter-clockwise cyclic order, each as `(t, l, k)`,
                `k` = number of patch tiles at the leg's start vertex (1 or 2 in {6,4}).

  One layer (`step`) walks the boundary legs `b = (t, l, k)` in order and adds, if `k = 1`, a
  *vertex tile* `V` (it touches the patch only at the start vertex of `b`), then always an
  *edge tile* `E` glued to `b`.  Legs of the new tiles (counter-clockwise):
     `E`: 0 glued to `b`, 1 left radial edge, 2 3 4 outer, 5 right radial edge;
     `V`: 0 right radial edge, 1 left radial edge, 2 3 4 5 outer.
  Consecutive ring tiles share a radial edge: right leg of ring tile `j` with leg 1 of ring
  tile `j+1` (cyclically).  The new boundary is the outer legs in ring order; the start vertex
  of the first outer leg of a new tile is a radial vertex (2 tiles), the others have 1 tile.

  The vertex-level realisation (tile vertex cycles; every interior vertex in exactly 4 tiles,
  every glued edge shared in opposite orientation, Euler characteristic 1) and a graph
  isomorphism with an independent Poincaré-disk construction are checked by the Python
  instrument `evidence/code/wall3_rt.py`, not here.
-/
import Mathlib.Data.List.Rotate
import HappyQEC.Data

namespace HappyQEC.Tiling

/-- A tile of a new layer ring: a vertex tile, or an edge tile glued to boundary leg `(t, l)`. -/
inductive RT where
  | V : RT
  | E : ℕ → ℕ → RT
  deriving DecidableEq, Repr

/-- A boundary leg `(tile, leg, k)`. -/
abbrev BLeg := ℕ × ℕ × ℕ

/-- A patch of the tiling, by its legs. -/
structure Patch where
  nT : ℕ
  internal : List (ℕ × ℕ × ℕ × ℕ)
  bnd : List BLeg
  deriving DecidableEq, Repr

/-- The ring of new tiles in order: per boundary leg, a `V` tile if `k = 1`, then an `E` tile. -/
def ringOf : List BLeg → List RT
  | [] => []
  | (t, l, k) :: bs => (if k = 1 then [RT.V, RT.E t l] else [RT.E t l]) ++ ringOf bs

/-- Outer (new boundary) legs of ring tile with id `i`. -/
def outer (i : ℕ) : RT → List BLeg
  | .V => [(i, 2, 2), (i, 3, 1), (i, 4, 1), (i, 5, 1)]
  | .E _ _ => [(i, 2, 2), (i, 3, 1), (i, 4, 1)]

/-- The leg glued to the next ring tile. -/
def rightLeg : RT → ℕ
  | .V => 0
  | .E _ _ => 5

/-- Outer legs of the ring, tile ids from `i`. -/
def outerOf : ℕ → List RT → List BLeg
  | _, [] => []
  | i, x :: xs => outer i x ++ outerOf (i + 1) xs

/-- Inward gluings: edge tile with id `i` glued by its leg 0 to its boundary leg `(t, l)`. -/
def inwardOf : ℕ → List RT → List (ℕ × ℕ × ℕ × ℕ)
  | _, [] => []
  | i, .V :: xs => inwardOf (i + 1) xs
  | i, .E t l :: xs => (t, l, i, 0) :: inwardOf (i + 1) xs

/-- Radial gluings: ring tile `j` (id `n + j`) to ring tile `j + 1` (cyclically). -/
def radialOf (n : ℕ) (ring : List RT) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range ring.length).map fun j =>
    (n + j, rightLeg (ring.getD j .V), n + (j + 1) % ring.length, 1)

/-- **One layer**: the radius-`r+1` patch from the radius-`r` patch. -/
def step (P : Patch) : Patch where
  nT := P.nT + (ringOf P.bnd).length
  internal := P.internal ++ inwardOf P.nT (ringOf P.bnd) ++ radialOf P.nT (ringOf P.bnd)
  bnd := outerOf P.nT (ringOf P.bnd)

/-- Radius 0: one hexagon, six boundary legs, each start vertex in one tile. -/
def centre : Patch where
  nT := 1
  internal := []
  bnd := (List.range 6).map fun l => (0, l, 1)

/-- **The radius-`r` HaPPY hexagon patch**, for every `r`. -/
def patch : ℕ → Patch
  | 0 => centre
  | r + 1 => step (patch r)

/-! ## Counting -/

/-- Number of boundary legs whose start vertex lies in exactly one patch tile. -/
def nOnes : List BLeg → ℕ
  | [] => 0
  | (_, _, k) :: bs => (if k = 1 then 1 else 0) + nOnes bs

def nV : List RT → ℕ
  | [] => 0
  | .V :: xs => 1 + nV xs
  | .E _ _ :: xs => nV xs

def nE : List RT → ℕ
  | [] => 0
  | .V :: xs => nE xs
  | .E _ _ :: xs => 1 + nE xs

lemma nOnes_append (a b : List BLeg) : nOnes (a ++ b) = nOnes a + nOnes b := by
  induction a with
  | nil => simp [nOnes]
  | cons x xs ih => obtain ⟨_, _, k⟩ := x; simp [nOnes, ih]; omega

lemma nV_append (a b : List RT) : nV (a ++ b) = nV a + nV b := by
  induction a with
  | nil => simp [nV]
  | cons x xs ih => cases x <;> simp [nV, ih]; omega

lemma nE_append (a b : List RT) : nE (a ++ b) = nE a + nE b := by
  induction a with
  | nil => simp [nE]
  | cons x xs ih => cases x <;> simp [nE, ih]; omega

lemma length_eq_nV_add_nE (xs : List RT) : xs.length = nV xs + nE xs := by
  induction xs with
  | nil => simp [nV, nE]
  | cons x xs ih => cases x <;> simp [nV, nE, ih] <;> omega

lemma outerOf_length (i : ℕ) (xs : List RT) :
    (outerOf i xs).length = 4 * nV xs + 3 * nE xs := by
  induction xs generalizing i with
  | nil => simp [outerOf, nV, nE]
  | cons x xs ih => cases x <;> simp [outerOf, outer, nV, nE, ih] <;> omega

lemma nOnes_outerOf (i : ℕ) (xs : List RT) :
    nOnes (outerOf i xs) = 3 * nV xs + 2 * nE xs := by
  induction xs generalizing i with
  | nil => simp [outerOf, nOnes, nV, nE]
  | cons x xs ih => cases x <;> simp [outerOf, outer, nOnes, nV, nE, ih] <;> omega

lemma nV_ringOf (bs : List BLeg) : nV (ringOf bs) = nOnes bs := by
  induction bs with
  | nil => simp [ringOf, nV, nOnes]
  | cons b bs ih =>
    obtain ⟨t, l, k⟩ := b
    by_cases hk : k = 1 <;> simp [ringOf, nV, nOnes, hk, ih]

lemma nE_ringOf (bs : List BLeg) : nE (ringOf bs) = bs.length := by
  induction bs with
  | nil => simp [ringOf, nE]
  | cons b bs ih =>
    obtain ⟨t, l, k⟩ := b
    by_cases hk : k = 1 <;> simp [ringOf, nE, hk, ih] <;> omega

lemma ringOf_length (bs : List BLeg) : (ringOf bs).length = bs.length + nOnes bs := by
  rw [length_eq_nV_add_nE, nV_ringOf, nE_ringOf]; omega

lemma inwardOf_length (i : ℕ) (xs : List RT) : (inwardOf i xs).length = nE xs := by
  induction xs generalizing i with
  | nil => simp [inwardOf, nE]
  | cons x xs ih => cases x <;> simp [inwardOf, nE, ih]; omega

/-- The pair (boundary-leg count, count of legs with `k = 1`) at radius `r`, as a recursion. -/
def counts : ℕ → ℕ × ℕ
  | 0 => (6, 6)
  | r + 1 => (3 * (counts r).1 + 4 * (counts r).2, 2 * (counts r).1 + 3 * (counts r).2)

/-- Boundary-leg count as a function of `r`. -/
def bLen (r : ℕ) : ℕ := (counts r).1

/-- Count of boundary legs whose start vertex is in one tile. -/
def bOnes (r : ℕ) : ℕ := (counts r).2

/-- Tile count as a function of `r`. -/
def nTiles : ℕ → ℕ
  | 0 => 1
  | r + 1 => nTiles r + bLen r + bOnes r

/-- **Structural lemma 1 (layer `r+1` from layer `r`, counts).** The radius-`r+1` boundary
    has `3·n + 4·a` legs and `2·n + 3·a` of them start at a one-tile vertex, where `n`, `a`
    are the same two counts at radius `r`; the layer adds `n + a` tiles and `2n + a` glued
    edges (`n` inward, `n + a` radial). -/
theorem step_counts (P : Patch) :
    (step P).bnd.length = 3 * P.bnd.length + 4 * nOnes P.bnd ∧
    nOnes (step P).bnd = 2 * P.bnd.length + 3 * nOnes P.bnd ∧
    (step P).nT = P.nT + P.bnd.length + nOnes P.bnd ∧
    (step P).internal.length = P.internal.length + 2 * P.bnd.length + nOnes P.bnd := by
  simp only [step, outerOf_length, nOnes_outerOf, nV_ringOf, nE_ringOf, ringOf_length,
    List.length_append, inwardOf_length, radialOf, List.length_map, List.length_range]
  omega

/-- **Structural lemma 2 (boundary-leg count as a function of `r`).** For every `r`, the
    radius-`r` patch has `bLen r` boundary legs, `bOnes r` of them with `k = 1`, and
    `nTiles r` tiles. -/
theorem patch_counts (r : ℕ) :
    (patch r).bnd.length = bLen r ∧ nOnes (patch r).bnd = bOnes r ∧
    (patch r).nT = nTiles r := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨s1, s2, s3, -⟩ := step_counts (patch r)
    refine ⟨?_, ?_, ?_⟩
    · show (step (patch r)).bnd.length = _; rw [s1, h1, h2]; rfl
    · show nOnes (step (patch r)).bnd = _; rw [s2, h1, h2]; rfl
    · show (step (patch r)).nT = _; rw [s3, h1, h2, h3]; rfl

/-- **Structural lemma 3 (closed recursion).** The boundary-leg count obeys
    `bLen (r+2) = 6·bLen (r+1) − bLen r` (characteristic roots `3 ± 2√2`, growth ≈ 5.83×
    per layer), with `bLen 0 = 6`, `bLen 1 = 42`. -/
theorem bLen_rec (r : ℕ) : bLen (r + 2) + bLen r = 6 * bLen (r + 1) := by
  simp only [bLen, counts]; omega

theorem bLen_values :
    [bLen 0, bLen 1, bLen 2, bLen 3, bLen 4, bLen 5] = [6, 42, 246, 1434, 8358, 48714] ∧
    [nTiles 0, nTiles 1, nTiles 2, nTiles 3, nTiles 4, nTiles 5] = [1, 13, 85, 505, 2953, 17221] := by
  decide

/-- Every boundary leg of every radius has `k ∈ {1, 2}`. -/
theorem patch_bnd_k (r : ℕ) : ∀ b ∈ (patch r).bnd, b.2.2 = 1 ∨ b.2.2 = 2 := by
  have hout : ∀ (i : ℕ) (xs : List RT), ∀ b ∈ outerOf i xs, b.2.2 = 1 ∨ b.2.2 = 2 := by
    intro i xs
    induction xs generalizing i with
    | nil => simp [outerOf]
    | cons x xs ih =>
      intro b hb
      simp only [outerOf, List.mem_append] at hb
      rcases hb with hb | hb
      · cases x <;> simp only [outer, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
          rcases hb with rfl | rfl | rfl | rfl <;> simp
      · exact ih _ b hb
  cases r with
  | zero => intro b hb; simp [patch, centre] at hb; obtain ⟨l, -, rfl⟩ := hb; simp
  | succ r => exact hout _ _

/-- **Structural lemma 4 (layer `r+1` is built on layer `r`).** The radius-`r` patch's glued
    edges are a prefix of the radius-`r+1` patch's, and the tile count does not decrease.
    (That new glued edges and boundary legs lie on tiles `< nT` is `tilesOK_patch`, Order.lean.) -/
theorem patch_succ_extends (r : ℕ) :
    (patch r).internal <+: (patch (r + 1)).internal ∧ (patch r).nT ≤ (patch (r + 1)).nT := by
  refine ⟨?_, ?_⟩
  · show (patch r).internal <+: (step (patch r)).internal
    simp only [step, List.append_assoc]; exact List.prefix_append _ _
  · show (patch r).nT ≤ (step (patch r)).nT
    simp only [step]; omega

/-! ## Legs partition (finite radii, by the kernel) -/

/-- All leg ends occurring in the patch: boundary legs, then both ends of every glued edge. -/
def legEnds (P : Patch) : List (ℕ × ℕ) :=
  P.bnd.map (fun b => (b.1, b.2.1)) ++ P.internal.flatMap (fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)])

/-- All legs `(t, l)`, `t < nT`, `l < 6`. -/
def allLegs (P : Patch) : List (ℕ × ℕ) :=
  (List.range P.nT).flatMap fun t => (List.range 6).map fun l => (t, l)

/-- The patch is a gluing: every leg of every tile occurs exactly once, as a boundary leg or as
    one end of one glued edge. -/
def LegsPartition (P : Patch) : Prop := (legEnds P).Perm (allLegs P)

instance (P : Patch) : Decidable (LegsPartition P) := by unfold LegsPartition; infer_instance

theorem legsPartition_0 : LegsPartition (patch 0) := by decide +kernel
theorem legsPartition_1 : LegsPartition (patch 1) := by decide +kernel
theorem legsPartition_2 : LegsPartition (patch 2) := by decide +kernel

/-! ## Radius 1 is the parent's 13-tile network -/

/-- Tile map: tile `t` of `patch 1` is tile `piMap[t]` of `HappyQEC.Data` (parent 5b4fd229). -/
def piMap : List ℕ := [0, 8, 1, 7, 2, 9, 3, 10, 4, 11, 5, 12, 6]

/-- Leg rotation per tile: leg `l` of tile `t` is leg `(l + rhoMap[t]) % 6` of `piMap[t]`
    (a cyclic rotation, so counter-clockwise order is kept; the centre is not rotated). -/
def rhoMap : List ℕ := [0, 5, 4, 0, 3, 1, 2, 2, 1, 3, 0, 4, 5]

def mapLeg (t l : ℕ) : ℕ × ℕ := (piMap.getD t 0, (l + rhoMap.getD t 0) % 6)

/-- An unordered glued edge, by leg codes `6t + l`. -/
def normEdge (a b : ℕ × ℕ) : ℕ × ℕ :=
  (min (6 * a.1 + a.2) (6 * b.1 + b.2), max (6 * a.1 + a.2) (6 * b.1 + b.2))

/-- **Radius 1 matches the parent's network.** `patch 1` has 13 tiles; under the tile
    bijection `piMap` and the per-tile cyclic leg rotations `rhoMap`, its 18 glued edges are
    exactly the parent's `Data.internal` (as unordered leg pairs, as a multiset) and its 42
    boundary legs, in cyclic order, are the parent's `Data.boundary` read from position 38. -/
theorem patch_one_matches_parent :
    (patch 1).nT = Data.nTiles ∧
    piMap.Perm (List.range 13) ∧ rhoMap.length = 13 ∧
    ((patch 1).internal.map fun q => normEdge (mapLeg q.1 q.2.1) (mapLeg q.2.2.1 q.2.2.2)).Perm
      (Data.internal.map fun q => normEdge (q.1, q.2.1) (q.2.2.1, q.2.2.2)) ∧
    (patch 1).bnd.map (fun b => mapLeg b.1 b.2.1) = Data.boundary.rotate 38 := by
  decide +kernel

end HappyQEC.Tiling
