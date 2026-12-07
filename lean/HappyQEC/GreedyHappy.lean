/-
  HappyQEC/GreedyHappy.lean — the generic greedy algorithm (`HappyQEC.Greedy`) on the graded
  13-tile HaPPY network.

  * `happyNet_internal`, `happyNet_bdy`: the generic network `happyNet` is exactly the graded
    network of `HappyQEC.Data` (same internal edges, same boundary legs in the same order).
  * `cut_eq`: for every region `A` and every tile set `m`, the generic cut length
    `happyNet.cutSize A m` equals the graded `MinCut.cut A m` (the cut that `IsMinCut` is about).
  * `greedyOK s len`: the kernel-checkable statement "the greedy cut of region (s, len) is the
    min cut", checked against the graded max-flow certificate `certFor s len` (edge-disjoint
    walks + a witness partition). `greedyOK_sound` turns `true` into `IsMinCut`.
-/
import HappyQEC.GreedyLits
import HappyQEC.MinCut
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 100000

namespace HappyQEC.GreedyHappy
open HappyQEC.Greedy HappyQEC.MinCut HappyQEC.Data

noncomputable section

/-- the graded internal edges as tile pairs (position `e` of the list) -/
def intTile (e : Nat) : Nat × Nat :=
  ((nth internal (0, 0, 0, 0) e).1, (nth internal (0, 0, 0, 0) e).2.2.1)

/-- the tile of graded boundary leg `b` -/
def bdyTile (b : Nat) : Nat := (nth boundary (0, 0) b).1

theorem happyNet_nT : happyNet.nT = 13 := rfl

/-- the generic network has the graded internal edges, in order -/
theorem happyNet_internal : happyNet.internal = (List.range 18).map intTile := by decide +kernel

/-- the generic network has the graded boundary legs, in cyclic order -/
theorem happyNet_bdy : happyNet.bdy = (List.range 42).map (fun b => (b, bdyTile b)) := by
  decide +kernel

/-- the same lists, stated against `Data.internal` / `Data.boundary` directly -/
theorem happyNet_internal' : happyNet.internal = internal.map (fun e => (e.1, e.2.2.1)) := by
  decide +kernel

theorem happyNet_bdy' : happyNet.bdy = (List.range 42).zip (boundary.map Prod.fst) := by
  decide +kernel

theorem happyNet_noSelfLoop : happyNet.NoSelfLoop := by
  intro e he
  rw [happyNet_internal'] at he
  revert e
  decide +kernel

theorem intTile_lt : ∀ e, e < 18 → (intTile e).1 < 13 ∧ (intTile e).2 < 13 := by decide +kernel

theorem bdyTile_lt : ∀ b, b < 42 → bdyTile b < 13 := by decide +kernel

theorem side_tile (m v : Nat) (hv : v < 13) : side m v = m.testBit v := by
  have h1 : (v == 13) = false := by
    cases h : v == 13
    · rfl
    · exact absurd (beq_iff_eq.mp h) (by omega)
  simp [side, h1, hv]

theorem cut_int (A m : Nat) :
    (List.range 18).countP (crosses A m) = ((List.range 18).map intTile).countP (Net.cutI m) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro e he
  have he' : e < 18 := List.mem_range.mp he
  obtain ⟨h1, h2⟩ := intTile_lt e he'
  have hep : endpoints A e = intTile e := by simp [endpoints, he', intTile]
  simp only [Function.comp, crosses, hep, Net.cutI]
  rw [side_tile m _ h1, side_tile m _ h2]

theorem cut_bdy (A m : Nat) :
    ((List.range 42).map (18 + ·)).countP (crosses A m) =
      ((List.range 42).map (fun b => (b, bdyTile b))).countP (Net.cutB A m) := by
  rw [List.countP_map, List.countP_map]
  apply List.countP_congr
  intro b hb
  have hb' : b < 42 := List.mem_range.mp hb
  have ht := bdyTile_lt b hb'
  have hep : endpoints A (18 + b) = (bdyTile b, if A.testBit b then 13 else 14) := by
    have hn : ¬ (18 + b < 18) := by omega
    have hs : 18 + b - 18 = b := by omega
    simp [endpoints, hn, hs, bdyTile]
  simp only [Function.comp, crosses, hep, Net.cutB]
  rw [side_tile m _ ht]
  cases A.testBit b <;> simp [side]

/-- **Bridge.** The generic cut length is the graded cut, for every region and partition. -/
theorem cut_eq (A m : Nat) : MinCut.cut A m = happyNet.cutSize A m := by
  unfold MinCut.cut Net.cutSize
  rw [← List.countP_eq_length_filter, show (60 : Nat) = 18 + 42 from rfl, List.range_add,
    List.countP_append, happyNet_internal, happyNet_bdy, cut_int, cut_bdy]

/-- the per-region kernel check: the greedy cut of region `(s, len)` passes the graded
    min-cut certificate (witness partition + as many edge-disjoint walks as cut legs) -/
def greedyOK (s len : Nat) : Bool :=
  cutCertOK (interval s len)
    (happyNet.cutSize (interval s len) (happyNet.greedy (interval s len)))
    (certFor s len).1 (certFor s len).2

theorem greedyOK_sound (s len : Nat) (h : greedyOK s len = true) :
    IsMinCut (interval s len)
      (happyNet.cutSize (interval s len) (happyNet.greedy (interval s len))) :=
  cutCertOK_sound _ _ _ _ h

end
end HappyQEC.GreedyHappy
