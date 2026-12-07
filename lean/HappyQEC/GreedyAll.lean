/-
  HappyQEC/GreedyAll.lean — **headline (bar 3): on the graded 13-tile HaPPY network, the greedy
  cut equals the min cut for every one of the 42 × 41 = 1722 contiguous boundary regions.**

  * `greedy_rows`: the 1722 per-region kernel checks (`GreedyRows/G00..G41`, theorems
    `gSS_LL`), assembled.
  * `greedy_eq_mincut`: the greedy cut length of every contiguous region is its min cut.
  * `greedy_partition_min`: the greedy tile set itself is a minimal partition (< 2^13, cuts
    exactly the min-cut number of legs).
  * `greedy_any_order`: the same for every stopping run of the greedy algorithm, in any order.
  * `greedy_entropy`: with the graded RT theorems, greedy cut = stabilizer entropy, and the von
    Neumann entropy of the contracted boundary state is (greedy cut) · ln 2.
  * `strictBad_iff`: the 138 regions counted by `GreedyNeg.strict_count` are exactly those where
    the strict-majority variant misses the min cut (negative control).
-/
import HappyQEC.GreedyRows.G00
import HappyQEC.GreedyRows.G01
import HappyQEC.GreedyRows.G02
import HappyQEC.GreedyRows.G03
import HappyQEC.GreedyRows.G04
import HappyQEC.GreedyRows.G05
import HappyQEC.GreedyRows.G06
import HappyQEC.GreedyRows.G07
import HappyQEC.GreedyRows.G08
import HappyQEC.GreedyRows.G09
import HappyQEC.GreedyRows.G10
import HappyQEC.GreedyRows.G11
import HappyQEC.GreedyRows.G12
import HappyQEC.GreedyRows.G13
import HappyQEC.GreedyRows.G14
import HappyQEC.GreedyRows.G15
import HappyQEC.GreedyRows.G16
import HappyQEC.GreedyRows.G17
import HappyQEC.GreedyRows.G18
import HappyQEC.GreedyRows.G19
import HappyQEC.GreedyRows.G20
import HappyQEC.GreedyRows.G21
import HappyQEC.GreedyRows.G22
import HappyQEC.GreedyRows.G23
import HappyQEC.GreedyRows.G24
import HappyQEC.GreedyRows.G25
import HappyQEC.GreedyRows.G26
import HappyQEC.GreedyRows.G27
import HappyQEC.GreedyRows.G28
import HappyQEC.GreedyRows.G29
import HappyQEC.GreedyRows.G30
import HappyQEC.GreedyRows.G31
import HappyQEC.GreedyRows.G32
import HappyQEC.GreedyRows.G33
import HappyQEC.GreedyRows.G34
import HappyQEC.GreedyRows.G35
import HappyQEC.GreedyRows.G36
import HappyQEC.GreedyRows.G37
import HappyQEC.GreedyRows.G38
import HappyQEC.GreedyRows.G39
import HappyQEC.GreedyRows.G40
import HappyQEC.GreedyRows.G41
import HappyQEC.HappyVN
import HappyQEC.GreedyNeg

namespace HappyQEC.GreedyHappy
open HappyQEC.Greedy HappyQEC.MinCut
open Quantum Quantum.StabilizerGroup HappyQEC HappyQEC.Boundary HappyQEC.HappyState
open HappyQEC.VonNeumann HappyQEC.Spectral

/-- the 1722 per-region checks -/
theorem greedy_rows : ∀ s < 42, ∀ len, 0 < len → len < 42 → greedyOK s len = true := by
  intro s hs
  interval_cases s
  exacts [grow00, grow01, grow02, grow03, grow04, grow05, grow06, grow07, grow08, grow09, grow10, grow11, grow12, grow13, grow14, grow15, grow16, grow17, grow18, grow19, grow20, grow21, grow22, grow23, grow24, grow25, grow26, grow27, grow28, grow29, grow30, grow31, grow32, grow33, grow34, grow35, grow36, grow37, grow38, grow39, grow40, grow41]

/-- **Greedy = min cut, all 1722 contiguous regions.** -/
theorem greedy_eq_mincut : ∀ s < 42, ∀ len, 0 < len → len < 42 →
    IsMinCut (interval s len)
      (happyNet.cutSize (interval s len) (happyNet.greedy (interval s len))) := by
  intro s hs len h0 h42
  exact greedyOK_sound s len (greedy_rows s hs len h0 h42)

/-- **The greedy partition is a minimal partition**, for all 1722 regions. -/
theorem greedy_partition_min : ∀ s < 42, ∀ len, 0 < len → len < 42 →
    happyNet.greedy (interval s len) < 2 ^ 13 ∧
      IsMinCut (interval s len) (MinCut.cut (interval s len) (happyNet.greedy (interval s len))) := by
  intro s hs len h0 h42
  rw [cut_eq]
  exact ⟨greedy_lt _, greedy_eq_mincut s hs len h0 h42⟩

/-- **Any order.** Every run of the greedy algorithm that absorbs tiles one at a time, in any
    order, and stops when no tile has at least half its legs held, ends with a min cut. -/
theorem greedy_any_order : ∀ s < 42, ∀ len, 0 < len → len < 42 → ∀ W : Nat,
    Relation.ReflTransGen (happyNet.Step (interval s len)) 0 W →
    happyNet.Stuck (interval s len) W →
    IsMinCut (interval s len) (happyNet.cutSize (interval s len) W) := by
  intro s hs len h0 h42 W hr hst
  rw [happyNet.greedy_eq_of_run _ W hr hst]
  exact greedy_eq_mincut s hs len h0 h42

/-- **Greedy cut = entropy.** With the graded RT theorems (`HappyVN.happy_rt_vonNeumann`): for
    every contiguous region, the greedy cut length equals the stabilizer entropy of the region
    in the contracted HaPPY state, and the von Neumann entropy of the reduced boundary state is
    (greedy cut length) · ln 2. -/
theorem greedy_entropy : ∀ s < 42, ∀ len, 0 < len → len < 42 →
    happyNet.cutSize (interval s len) (happyNet.greedy (interval s len)) =
        stabEntropy happyGroup (regionOf (interval s len)) ∧
      vnEntropy (reducedState_isHermitian (regionOf (interval s len)) vecH) =
        (happyNet.cutSize (interval s len) (happyNet.greedy (interval s len)) : ℝ) *
          Real.log 2 := by
  intro s hs len h0 h42
  obtain ⟨h1, h2⟩ := HappyVN.happy_rt_vonNeumann s hs len h0 h42
  have hc := HappyVN.isMinCut_unique (greedy_eq_mincut s hs len h0 h42) h2
  exact ⟨hc, by rw [h1, hc]⟩

/-- the regions counted by `strict_count` are exactly those where the strict cut is not the min cut -/
theorem strictBad_iff : ∀ s < 42, ∀ len, 0 < len → len < 42 →
    (strictBad s len = true ↔
      ¬ IsMinCut (interval s len)
        (happyNet.cutSize (interval s len) (greedyS happyNet (interval s len)))) := by
  intro s hs len h0 h42
  have hg := greedy_eq_mincut s hs len h0 h42
  constructor
  · intro hb hm
    have := HappyVN.isMinCut_unique hm hg
    simp [strictBad, this] at hb
  · intro hn
    cases hb : strictBad s len
    · exfalso; apply hn
      simp only [strictBad, bne_eq_false_iff_eq] at hb
      rw [hb]; exact hg
    · rfl

end HappyQEC.GreedyHappy
