/-
  HappyQEC/Family.lean — gap 3d attempt: RT for a whole parametric family, the one-tile networks.

  A one-tile network is a single perfect tensor with all `n` legs on the boundary. Its only two
  cuts put the tile with `A` (cutting the `n − |A|` legs of `Aᶜ`) or with `Aᶜ` (cutting the
  `|A|` legs of `A`), so its min cut is `min |A| (n − |A|)`.

  * `IsPerfectStab S` — a stabilizer state is perfect (HaPPY Definition 2 in stabilizer
    language): no element of `S` other than the identity acts only inside a region of at most
    half the qubits.
  * `rt_one_tile` (**RT, every size `n`**): for every QECLean `[[n, 0]]` code whose state is
    perfect and every region `A`, `stabEntropy A` is the min cut (`IsOneTileMinCut`); its value
    is `min |A| (n − |A|)` (`stabEntropy_one_tile`).

  `oneTileCut A b` counts the legs a partition cuts, and `IsOneTileMinCut` is the min over both
  partitions, as `MinCut.IsMinCut` is for the 13-tile graph.

  Multi-tile families (the HaPPY tilings of growing radius) are not covered: see the gap ledger.
-/
import HappyQEC.Symmetry

namespace HappyQEC.Family

open HappyQEC Quantum

variable {n : ℕ}

/-- **Perfect stabilizer state**: only the identity is supported on a region of size `≤ n/2`. -/
def IsPerfectStab (S : StabilizerGroup n) : Prop :=
  ∀ A : Finset (Fin n), 2 * A.card ≤ n → ∀ g ∈ regionSet S A, g = 1

/-- legs cut by a partition of the one-tile network: leg `i` joins the tile to the source if
    `i ∈ A`, else to the sink; `withA` says whether the tile is on the source side. A leg is cut
    when its two ends are on different sides. -/
def oneTileCut (A : Finset (Fin n)) (withA : Bool) : ℕ :=
  (Finset.univ.filter (fun i => decide (i ∈ A) ≠ withA)).card

/-- `c` is the min cut of the one-tile network for region `A`: both partitions cut at least `c`
    legs and one cuts exactly `c` (the one-tile analogue of `MinCut.IsMinCut`). -/
def IsOneTileMinCut (A : Finset (Fin n)) (c : ℕ) : Prop :=
  (∀ b : Bool, c ≤ oneTileCut A b) ∧ ∃ b : Bool, oneTileCut A b = c

lemma oneTileCut_true (A : Finset (Fin n)) : oneTileCut A true = n - A.card := by
  unfold oneTileCut
  have : (Finset.univ.filter (fun i => decide (i ∈ A) ≠ true)) = Aᶜ := by
    ext i; simp
  rw [this, Finset.card_compl, Fintype.card_fin]

lemma oneTileCut_false (A : Finset (Fin n)) : oneTileCut A false = A.card := by
  unfold oneTileCut
  have : (Finset.univ.filter (fun i => decide (i ∈ A) ≠ false)) = A := by
    ext i; simp
  rw [this]

/-- the one-tile min cut is `min |A| (n − |A|)` -/
lemma isOneTileMinCut_min (A : Finset (Fin n)) : IsOneTileMinCut A (min A.card (n - A.card)) := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b
    · rw [oneTileCut_false]; exact min_le_left _ _
    · rw [oneTileCut_true]; exact min_le_right _ _
  · rcases le_total A.card (n - A.card) with h | h
    · exact ⟨false, by rw [oneTileCut_false, min_eq_left h]⟩
    · exact ⟨true, by rw [oneTileCut_true, min_eq_right h]⟩

lemma stabEntropy_small (S : StabilizerGroup n) (hS : IsPerfectStab S) (A : Finset (Fin n))
    (hA : 2 * A.card ≤ n) : stabEntropy S A = A.card := by
  have hset : regionSet S A = {1} := by
    ext g
    constructor
    · intro hg
      exact hS A hA g hg
    · rintro rfl
      exact ⟨S.toSubgroup.one_mem, fun i _ => rfl⟩
  rw [stabEntropy, hset, Nat.card_unique, Nat.log_one_right, Nat.sub_zero]

/-- The entropy of a perfect stabilizer state: `min |A| (n − |A|)` on every region. -/
theorem stabEntropy_one_tile (C : StabilizerGroup.StabilizerCode n 0)
    (hC : IsPerfectStab C.toStabilizerGroup) (A : Finset (Fin n)) :
    stabEntropy C.toStabilizerGroup A = min A.card (n - A.card) := by
  by_cases h : 2 * A.card ≤ n
  · rw [stabEntropy_small _ hC A h, min_eq_left (by omega)]
  · have hAc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [stabEntropy_compl, stabEntropy_small _ hC Aᶜ (by rw [hAc]; omega), hAc,
      min_eq_right (by omega)]

/-- **RT for the one-tile family, all sizes**: the stabilizer entropy of every region is the min
    cut of the one-tile network over its two partitions. -/
theorem rt_one_tile (C : StabilizerGroup.StabilizerCode n 0)
    (hC : IsPerfectStab C.toStabilizerGroup) (A : Finset (Fin n)) :
    IsOneTileMinCut A (stabEntropy C.toStabilizerGroup A) := by
  rw [stabEntropy_one_tile C hC A]
  exact isOneTileMinCut_min A

end HappyQEC.Family
