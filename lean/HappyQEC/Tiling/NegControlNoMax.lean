/-
  HappyQEC/Tiling/NegControlNoMax.lean — the curvature lemma NoInteriorMax.

  **Negative controls: the statement can be false, and the checker can say no.**
  1. `ctrl4`: a hand-built "mosaic" whose skeleton is the 4-cycle 0–1–2–3–0, with corner 2
     counted as interior (it lies in four tiles) and corner 0 as boundary (one tile). From 0,
     corner 2 is at distance 2 and both its neighbours at distance 1: an interior peak (S0's
     4-cycle control). Proved: `¬ ctrl4.NoInteriorMax`, and the checker rejects it.
  2. A corrupted certificate on the real `vpatch 1` (one distance changed) is rejected.
  3. The passing twin: the true certificates pass (`nomaxOK_1`, NoMaxSmall1.lean).
-/
import HappyQEC.Tiling.NoMaxSmall1

set_option autoImplicit false
set_option maxRecDepth 100000

namespace HappyQEC.Tiling

/-- Skeleton = 4-cycle 0-1-2-3 (from the first tile's six legs); three degenerate tiles make
    corner 2 lie in four tiles (self-loops are not edges of a `SimpleGraph`). -/
def ctrl4 : VPatch := ⟨4, [[0, 1, 2, 3, 0, 1], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2]]⟩

theorem ctrl4_boundary0 : ctrl4.IsBoundary 0 := by unfold VPatch.IsBoundary; decide
theorem ctrl4_interior2 : ctrl4.IsInterior 2 := by unfold VPatch.IsInterior; decide

theorem ctrl4_cert : certOK 4 ctrl4.edges 0 [0, 1, 2, 1] = true := by decide

theorem ctrl4_adj2 (w : ℕ) (h : ctrl4.skel.Adj 2 w) : w = 1 ∨ w = 3 := by
  rw [VPatch.skel_eq, adj_graphOf] at h
  obtain ⟨hne, hm⟩ := h
  have hE : ctrl4.edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 1), (1, 0), (2, 2), (2, 2), (2, 2),
      (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2),
      (2, 2), (2, 2), (2, 2)] := by decide
  rw [hE] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

/-- **The control has an interior peak**: `NoInteriorMax` is false for it. -/
theorem ctrl4_not_noInteriorMax : ¬ ctrl4.NoInteriorMax := by
  intro h
  obtain ⟨w, hw, hlt⟩ := h 0 2 ctrl4_boundary0 ctrl4_interior2
  have hd := dist_eq_of_certOK ctrl4_cert
  rw [VPatch.skel_eq] at hlt
  rcases ctrl4_adj2 w hw with rfl | rfl
  · rw [hd 2 (by norm_num), hd 1 (by norm_num)] at hlt; simp at hlt
  · rw [hd 2 (by norm_num), hd 3 (by norm_num)] at hlt; simp at hlt

/-- The checker rejects the control. -/
theorem ctrl4_checker_rejects : nomaxOK ctrl4 [(0, [0, 1, 2, 1])] = false := by decide

/-- A corrupted certificate for `vpatch 1`: boundary corner 6's certificate claims distance 5
    to its neighbour 7 (truly 1; edge 6–7 is a leg of tile 1). The checker rejects it.
    (Corner 0 would not do: at radius 1 it is interior and has no certificate.) -/
def certs1bad : List (ℕ × List ℕ) :=
  certs1.map fun p => if p.1 = 6 then (6, p.2.set 7 5) else p

theorem certs1bad_differs : certs1bad ≠ certs1 := by decide

theorem nomaxOK_1_bad : nomaxOK (vpatch 1) certs1bad = false := by decide +kernel

end HappyQEC.Tiling
