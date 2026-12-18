/-
  HappyQEC/S6/Assembly.lean — HaPPY RT for every radius, stage S6.

  **Assembly of the frozen statement `HappyRTAllRadii` from S2, S5 and the split hypothesis S4.**

  * S2 (CutBoundPatch.lean): for every radius `r`, boundary set `A` and tile set `m`,
    `stabEntropyP (patch r) A ≤ cutValue (patch r) A m`.
  * S5 (LowerBound.lean): if `M` is peelable from `A`, `W` is peelable from the complement and
    `M ∪ W` holds every tile, then `cutValue (patch r) A M ≤ stabEntropyP (patch r) A`.
  * S4 (proved in S4/Main.lean): `PeelSplit r A` — such `M`, `W` exist — for every `r` and every contiguous
    region `A`.

  Proved here, for every radius:
  * `isMinCut_of_split`: `PeelSplit r A → IsMinCutP (patch r) A (stabEntropyP (patch r) A)`;
  * `happyRTAllRadii_of_split`: (S4 for every r and every contiguous region) → `HappyRTAllRadii`;
  * `peelSplit_of_greedy`: the computable greedy closures decide `PeelSplit` at a given radius;
  * non-vacuity at r = 0: `peelSplit_zero` (kernel check over all 30 regions) and with it
    `happyRTAt_zero_of_split`.

  S4 itself (`PeelSplit r A` for every r) is proved in S4/Main.lean, which closes `HappyRTAllRadii`.
-/
import HappyQEC.S2.CutBoundPatch
import HappyQEC.S5.LowerBound

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace CutBound

open HappyQEC

/-- **The S4 hypothesis.** Tiles of `patch r` split (with possible overlap) into a set peelable
    from `A` and a set peelable from the complement of `A`. -/
def PeelSplit (r : ℕ) (A : Finset (Fin (patch r).bnd.length)) : Prop :=
  ∃ M W : Finset ℕ, Peelable (patch r) A M ∧ Peelable (patch r) Aᶜ W ∧
    ∀ t < (patch r).nT, t ∈ M ∨ t ∈ W

/-- **S5 on `patch r`.** A peel split gives entropy ≥ the cut of its `A`-side. -/
theorem cut_le_stabEntropyP (r : ℕ) (A : Finset (Fin (patch r).bnd.length)) (M W : Finset ℕ)
    (hM : Peelable (patch r) A M) (hW : Peelable (patch r) Aᶜ W)
    (hcov : ∀ t < (patch r).nT, t ∈ M ∨ t ∈ W) :
    cutValue (patch r) A M ≤ stabEntropyP (patch r) A := by
  unfold stabEntropyP
  rw [cutValue_eq]
  refine cut_le_entropy (tileBits_add gens513) tile_perfect (patch r) (legsPartition_all r)
    (noLoop_patch r) A M W hM hW hcov _ ?_ ?_
  · refine ⟨fun _ => (false, false), ?_⟩
    rw [Finset.mem_filter, bdyGroup, Finset.mem_image]
    refine ⟨⟨fun _ _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · intro q _
      rw [legBits_eq, legBits_eq, lb_zero (tileBits_add gens513), lb_zero (tileBits_add gens513)]
    · funext b
      exact lb_zero (tileBits_add gens513) _ _ _
    · intro b _; rfl
  · intro g hg
    rw [Finset.mem_filter, bdyGroup, Finset.mem_image] at hg
    obtain ⟨⟨c, hc, rfl⟩, hs⟩ := hg
    exact ⟨c, (Finset.mem_filter.mp hc).2, fun b hb => hs b hb, rfl⟩

/-- **RT at one region from a peel split** (S2 + S5): the stabilizer entropy is the minimum cut,
    attained by the `A`-side `M` of the split. -/
theorem isMinCut_of_split (r : ℕ) (A : Finset (Fin (patch r).bnd.length)) (h : PeelSplit r A) :
    IsMinCutP (patch r) A (stabEntropyP (patch r) A) := by
  obtain ⟨M, W, hM, hW, hcov⟩ := h
  refine ⟨fun m _ => stabEntropyP_le_cutValue r A m, M,
    Finset.mem_powerset.mpr (fun t ht => Finset.mem_range.mpr (hM.lt t ht)), ?_⟩
  exact le_antisymm (cut_le_stabEntropyP r A M W hM hW hcov) (stabEntropyP_le_cutValue r A M)

/-- **S6 assembly.** S4 for every radius and every contiguous region implies the frozen
    statement. -/
theorem happyRTAllRadii_of_split
    (h : ∀ r s len, s < (patch r).bnd.length → 0 < len → len < (patch r).bnd.length →
      PeelSplit r (contiguous _ s len)) : HappyRTAllRadii :=
  fun r s len h1 h2 h3 => isMinCut_of_split r _ (h r s len h1 h2 h3)

/-- The same at one radius. -/
theorem happyRTAt_of_split (r : ℕ)
    (h : ∀ s < (patch r).bnd.length, ∀ len < (patch r).bnd.length, 0 < len →
      PeelSplit r (contiguous _ s len)) : HappyRTAt r :=
  fun s hs len hl h0 => isMinCut_of_split r _ (h s hs len hl h0)

/-! ## Greedy closures (computable) -/

/-- One greedy round: add every tile with ≥ 3 reached legs. -/
def greedyStep (P : Patch) (A : Finset (Fin P.bnd.length)) (S : Finset ℕ) : Finset ℕ :=
  S ∪ (Finset.range P.nT).filter
    (fun t => t ∉ S ∧ 3 ≤ ((Finset.range 6).filter fun l => Reached P A S t l).card)

/-- `n` greedy rounds from the empty set. -/
def greedy (P : Patch) (A : Finset (Fin P.bnd.length)) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => greedyStep P A (greedy P A n)

theorem reached_mono {P : Patch} {A : Finset (Fin P.bnd.length)} {S S' : Finset ℕ} (h : S ⊆ S')
    {t l : ℕ} (hr : Reached P A S t l) : Reached P A S' t l := by
  rcases hr with hb | ⟨q, hq, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact Or.inl hb
  · exact Or.inr ⟨q, hq, Or.inl ⟨h1, h2, h h3⟩⟩
  · exact Or.inr ⟨q, hq, Or.inr ⟨h1, h2, h h3⟩⟩

theorem peelable_greedyStep {P : Patch} {A : Finset (Fin P.bnd.length)} {S : Finset ℕ}
    (hS : Peelable P A S) : Peelable P A (greedyStep P A S) := by
  classical
  let N := (Finset.range P.nT).filter
    (fun t => t ∉ S ∧ 3 ≤ ((Finset.range 6).filter fun l => Reached P A S t l).card)
  have key : ∀ N' : Finset ℕ, N' ⊆ N → Peelable P A (S ∪ N') := by
    intro N'
    induction N' using Finset.induction_on with
    | empty => intro _; simpa using hS
    | @insert a N'' ha ih =>
      intro hsub
      have hN'' := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have haN := hsub (Finset.mem_insert_self a N'')
      simp only [N, Finset.mem_filter, Finset.mem_range] at haN
      rw [Finset.union_insert]
      refine Peelable.add hN'' ?_ haN.1 ?_
      · rw [Finset.mem_union]; rintro (h | h)
        · exact haN.2.1 h
        · exact ha h
      · refine le_trans haN.2.2 (Finset.card_le_card ?_)
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, reached_mono Finset.subset_union_left hl.2⟩
  exact key N (Finset.Subset.refl _)

theorem peelable_greedy (P : Patch) (A : Finset (Fin P.bnd.length)) :
    ∀ n, Peelable P A (greedy P A n)
  | 0 => Peelable.empty
  | n + 1 => peelable_greedyStep (peelable_greedy P A n)

/-- `PeelSplit` from the greedy closures. -/
theorem peelSplit_of_greedy (r : ℕ) (A : Finset (Fin (patch r).bnd.length)) (n : ℕ)
    (h : ∀ t < (patch r).nT, t ∈ greedy (patch r) A n ∨ t ∈ greedy (patch r) Aᶜ n) :
    PeelSplit r A :=
  ⟨_, _, peelable_greedy _ _ n, peelable_greedy _ _ n, h⟩

/-! ## Non-vacuity at radius 0 -/

/-- Kernel check: at radius 0, the greedy closures cover the tile for all 30 regions. -/
theorem greedyCover_zero : ∀ s < (patch 0).bnd.length, ∀ len < (patch 0).bnd.length, 0 < len →
    ∀ t < (patch 0).nT, t ∈ greedy (patch 0) (contiguous _ s len) 1 ∨
      t ∈ greedy (patch 0) (contiguous _ s len)ᶜ 1 := by
  decide +kernel

theorem peelSplit_zero : ∀ s < (patch 0).bnd.length, ∀ len < (patch 0).bnd.length, 0 < len →
    PeelSplit 0 (contiguous _ s len) :=
  fun s hs len hl h0 => peelSplit_of_greedy 0 _ 1 (greedyCover_zero s hs len hl h0)

/-- RT at radius 0 through the S2 + S5 route (independent of `happyRTAt_zero`'s direct check). -/
theorem happyRTAt_zero_of_split : HappyRTAt 0 := happyRTAt_of_split 0 peelSplit_zero

end CutBound
end HappyQEC.Tiling
