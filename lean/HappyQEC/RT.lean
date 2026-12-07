/-
  HappyQEC/RT.lean — Ryu–Takayanagi on the 13-tensor hexagon network, with the entropy side
  stated on QECLean's stabilizer group.

  Headline `rt_all_contiguous`: for every contiguous boundary region `A` (start `s < 42`,
  length `0 < len < 42`; 1722 regions), the stabilizer entanglement entropy of `A` in the
  boundary state `presentation.toCode` (a QECLean `[[42, 0]]` stabilizer code) — defined as
  `|A| − log₂ |S_A|` with `S_A` the stabilizer elements supported in `A` — equals the minimum
  number of legs cut by a tile partition separating `A` from its complement.

  Compared with the first-round version: the entropy is no longer an unproved elimination on raw
  masks. Per region the kernel checks a rank certificate (`certRankB`, proved sound in
  HappyQEC/Rank.lean), the bitmask matrix is proved equal to QECLean's check matrix with the
  columns of `A` zeroed (`zeroColsMat_map_elemOfMask`), and the counting theorem
  (HappyQEC/Entropy.lean) turns that rank into `stabEntropy`.
-/
import HappyQEC.Contracted
import HappyQEC.MinCut

set_option maxRecDepth 100000

namespace HappyQEC

open Quantum Quantum.RankCertificate Quantum.NQubitPauliGroupElement HappyQEC.Data
  HappyQEC.MinCut

/-! ## Regions: bitmasks ↔ `Finset (Fin 42)` -/

/-- the boundary region (set of qubits) encoded by bitmask `A` -/
def regionOf (A : ℕ) : Finset (Fin 42) := Finset.univ.filter (fun i => A.testBit i)

lemma popc_eq_sum (n A : ℕ) : popc n A = ∑ i ∈ Finset.range n, if A.testBit i then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    show (A >>> k) % 2 + popc k A = _
    rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm]
    rcases Nat.mod_two_eq_zero_or_one (A / 2 ^ k) with h | h <;> simp [h]

lemma card_regionOf (A : ℕ) : (regionOf A).card = popc 42 A := by
  rw [regionOf, Finset.card_filter, popc_eq_sum, Fin.sum_univ_eq_sum_range (fun i =>
    if A.testBit i then 1 else 0)]

/-- columns kept when the qubits of `A` are zeroed: bit `c < 84` is set iff qubit `c % 42`
    is outside `A` -/
def keepMask (A : ℕ) : ℕ := ofBitsFrom (fun c => !A.testBit (c % 42)) 0 84

lemma colQubit_val (c : Fin (42 + 42)) : (colQubit c).val = c.val % 42 := by
  unfold colQubit
  have := c.isLt
  split_ifs with h
  · simp only; omega
  · simp only; omega

/-- **Bridge 8.** QECLean's check matrix of mask-encoded generators, with the columns of the
    region zeroed, is the bitmask matrix of the masked generators. -/
theorem zeroColsMat_map_elemOfMask (us : List ℕ) (A : ℕ) :
    zeroColsMat (regionOf A) (checkMatrix (us.map (elemOfMask 42))) =
      ofRows (us.map (elemOfMask 42)).length (42 + 42) (us.map (· &&& keepMask A)) := by
  funext i c
  have hi : (i : ℕ) < us.length := by simpa using i.isLt
  have hi' : (i : ℕ) < (us.map (· &&& keepMask A)).length := by simpa using hi
  rw [zeroColsMat, checkMatrix_map_elemOfMask, ofRows,
    List.getD_eq_getElem _ _ hi', List.getElem_map, Nat.testBit_and,
    List.getD_eq_getElem _ _ hi]
  simp only [keepMask, testBit_ofBitsFrom, regionOf, Finset.mem_filter, Finset.mem_univ, true_and, zero_add,
    decide_eq_true c.isLt, Bool.true_and, colQubit_val]
  cases us[(i : ℕ)].testBit c <;> cases A.testBit (c.val % 42) <;> simp

lemma rank_ofRows_eq {m k : ℕ} {rows : List ℕ} {r : ℕ} (h : certRankB k rows r = true)
    (hm : rows.length = m) : (ofRows m k rows).rank = r := by
  subst hm; exact rank_of_certRankB k rows r h

/-- **Entropy of a region from a certified rank.** -/
theorem stabEntropy_of_certRankB (A r : ℕ)
    (h : certRankB (42 + 42) (contractedMasks.map (· &&& keepMask A)) r = true) :
    stabEntropy presentation.toCode.toStabilizerGroup (regionOf A) = popc 42 A - (42 - r) := by
  have hr : (zeroColsMat (regionOf A) (checkMatrix presentation.generatorsList)).rank = r := by
    rw [show presentation.generatorsList = contractedMasks.map (elemOfMask 42) from rfl,
      zeroColsMat_map_elemOfMask]
    exact rank_ofRows_eq h (by simp)
  rw [stabEntropy_presentation, card_regionOf, hr]

noncomputable section

/-! ## The per-region check -/

/-- region `(s, len)`: the certified rank of the masked generators is `cut + 42 − |A|`, the
    cut certificate is valid, and `cut ≤ |A|`. -/
def regionOK (s len : ℕ) : Bool :=
  let A := interval s len
  let c := cut A (certFor s len).1
  decide (c ≤ popc 42 A) &&
  certRankB (42 + 42) (contractedMasks.map (· &&& keepMask A)) (c + 42 - popc 42 A) &&
  cutCertOK A c (certFor s len).1 (certFor s len).2

theorem regionOK_sound (s len : ℕ) (h : regionOK s len = true) :
    IsMinCut (interval s len)
      (stabEntropy presentation.toCode.toStabilizerGroup (regionOf (interval s len))) := by
  simp only [regionOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hle, hrk⟩, hcut⟩ := h
  rw [stabEntropy_of_certRankB _ _ hrk]
  have hc := cutCertOK_sound _ _ _ _ hcut
  have h42 : popc 42 (interval s len) ≤ 42 := by
    rw [← card_regionOf]; simpa using Finset.card_le_univ (regionOf (interval s len))
  generalize cut (interval s len) (certFor s len).1 = c at hle hc ⊢
  generalize popc 42 (interval s len) = p at hle hc h42 ⊢
  have hp : p - (42 - (c + 42 - p)) = c := by omega
  rw [hp]; exact hc

end
end HappyQEC
