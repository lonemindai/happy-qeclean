/-
  HappyQEC/S2/CutBoundPatch.lean — HaPPY RT for every radius, stage S2.

  **Entropy ≤ every cut for `patch r`, every r, every boundary set A, every tile set m.**
  The generic theorem of CutBound.lean, with its hypotheses discharged:
  * (T1) `tileBits gens513` is GF(2)-linear (`tileBits_add`, any generator list);
  * (T2) the HaPPY tile (`gens513`, eq. (A.5)) is perfect: a nonzero generator choice is the
         identity on at most 2 of the 6 legs (`tile_perfect`, kernel `decide` over 64 choices);
  * (P1) `legsPartition_all r`, (P2) `earlierCount_le_three r` (S0, every r);
  * (P3) `noLoop_patch r` (CutBound.lean, every r).
-/
import HappyQEC.Tiling.Statement
import HappyQEC.S2.CutBound

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace CutBound

open HappyQEC

/-- Bits of a generator choice `v` on leg `l` (the body of `legBits`). -/
def tileBits (gens : List (ℕ × ℕ)) (v : Fin 6 → Bool) (l : ℕ) : Bool × Bool :=
  ((List.finRange 6).foldl (fun acc j => xor acc (v j && (gens.getD j (0, 0)).1.testBit l)) false,
   (List.finRange 6).foldl (fun acc j => xor acc (v j && (gens.getD j (0, 0)).2.testBit l)) false)

theorem legBits_eq (P : Patch) (c : Fin P.nT → Fin 6 → Bool) (t l : ℕ) :
    legBits P c t l = lb (tileBits gens513) P c t l := rfl

theorem cutValue_eq (P : Patch) (A : Finset (Fin P.bnd.length)) (m : Finset ℕ) :
    cutValue P A m = cutV P A m := rfl

theorem foldl_xor (g : Fin 6 → Bool) (L : List (Fin 6)) (a : Bool) :
    L.foldl (fun acc j => xor acc (g j)) a = xor a (L.foldl (fun acc j => xor acc (g j)) false) := by
  induction L generalizing a with
  | nil => simp
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [ih (xor a (g j)), ih (xor false (g j))]
    cases a <;> cases g j <;> simp

theorem foldl_xor_add (f g b : Fin 6 → Bool) (L : List (Fin 6)) :
    L.foldl (fun acc j => xor acc (xor (f j) (g j) && b j)) false =
      xor (L.foldl (fun acc j => xor acc (f j && b j)) false)
        (L.foldl (fun acc j => xor acc (g j && b j)) false) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [foldl_xor (fun j => xor (f j) (g j) && b j), foldl_xor (fun j => f j && b j),
      foldl_xor (fun j => g j && b j), ih]
    generalize L.foldl (fun acc j => xor acc (f j && b j)) false = x
    generalize L.foldl (fun acc j => xor acc (g j && b j)) false = y
    cases f j <;> cases g j <;> cases b j <;> cases x <;> cases y <;> rfl

/-- (T1) for any generator list. -/
theorem tileBits_add (gens : List (ℕ × ℕ)) (v w : Fin 6 → Bool) (l : ℕ) :
    tileBits gens (fun j => xor (v j) (w j)) l = bx (tileBits gens v l) (tileBits gens w l) := by
  unfold tileBits bx
  rw [foldl_xor_add v w (fun j => (gens.getD j (0, 0)).1.testBit l),
    foldl_xor_add v w (fun j => (gens.getD j (0, 0)).2.testBit l)]

/-- (T2) the HaPPY six-leg tile is perfect. -/
theorem tile_perfect : ∀ v : Fin 6 → Bool, v ≠ (fun _ => false) →
    ((Finset.range 6).filter fun l => tileBits gens513 v l = (false, false)).card ≤ 2 := by
  decide +kernel

/-- **S2.** For every radius `r`, every set `A` of boundary legs and every set `m` of
    tiles (A's side of a cut), the stabilizer entropy of `A` is at most the cut value of `m`. -/
theorem stabEntropyP_le_cutValue (r : ℕ) (A : Finset (Fin (patch r).bnd.length))
    (m : Finset ℕ) : stabEntropyP (patch r) A ≤ cutValue (patch r) A m := by
  unfold stabEntropyP
  rw [cutValue_eq]
  refine entropy_le_cut (tileBits_add gens513) tile_perfect (patch r) (legsPartition_all r)
    (earlierCount_le_three r) (noLoop_patch r) A m _ ?_
  intro c hc hs
  rw [Finset.mem_filter, bdyGroup, Finset.mem_image]
  exact ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩, hs⟩

/-- **S2 corollary.** For every radius and every contiguous region, the stabilizer entropy
    is at most the cut value of every tile subset: the first conjunct of `IsMinCutP` in
    `HappyRTAllRadii`. -/
theorem happyRT_first_conjunct : ∀ r s len, s < (patch r).bnd.length → 0 < len →
    len < (patch r).bnd.length →
    ∀ m ∈ (Finset.range (patch r).nT).powerset,
      stabEntropyP (patch r) (contiguous _ s len) ≤ cutValue (patch r) (contiguous _ s len) m :=
  fun r _ _ _ _ _ m _ => stabEntropyP_le_cutValue r _ m

/-- The entropy is at most the minimum cut: if `c` is the minimum cut value of `A`, `S(A) ≤ c`. -/
theorem stabEntropyP_le_minCut (r : ℕ) (A : Finset (Fin (patch r).bnd.length)) (c : ℕ)
    (h : ∃ m ∈ (Finset.range (patch r).nT).powerset, cutValue (patch r) A m = c) :
    stabEntropyP (patch r) A ≤ c := by
  obtain ⟨m, -, hm⟩ := h
  exact hm ▸ stabEntropyP_le_cutValue r A m

/-- **What S4 must supply.** With S2, the frozen statement is equivalent to its second conjunct alone:
    for every radius and contiguous region, some tile subset cuts exactly `stabEntropyP` legs. -/
theorem happyRTAllRadii_iff_attained : HappyRTAllRadii ↔
    ∀ r s len, s < (patch r).bnd.length → 0 < len → len < (patch r).bnd.length →
      ∃ m ∈ (Finset.range (patch r).nT).powerset,
        cutValue (patch r) (contiguous _ s len) m = stabEntropyP (patch r) (contiguous _ s len) := by
  constructor
  · intro h r s len h1 h2 h3
    exact (h r s len h1 h2 h3).2
  · intro h r s len h1 h2 h3
    exact ⟨happyRT_first_conjunct r s len h1 h2 h3, h r s len h1 h2 h3⟩

end CutBound
end HappyQEC.Tiling
