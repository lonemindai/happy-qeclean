/-
  HappyQEC/Bitmask.lean — the bitmask speed layer and its bridge theorems to QECLean.

  A bitmask `m` stands for the n-qubit Pauli operator `opOfMask n m` whose X bit on qubit `i`
  is bit `i` of `m` and whose Z bit is bit `n + i` (QECLean's `rowMask` layout: X low, Z high).
  Every fast check below is a `Bool` function on `Nat`s; every one carries a theorem saying
  what it means for QECLean's own definitions (`toSymplectic`, `rowMask`, `symplecticInner`,
  multiplication in `NQubitPauliGroupElement`).
-/
import QEC

namespace HappyQEC

open Quantum
open Quantum.RankCertificate

/-! ## Masks ↔ QECLean Pauli operators -/

/-- the single-qubit Pauli `X^x Z^z` (up to phase) -/
def pauliOfBits : Bool → Bool → PauliOperator
  | false, false => .I
  | true, false => .X
  | true, true => .Y
  | false, true => .Z

@[simp] lemma xBit_pauliOfBits (a b : Bool) : xBit (pauliOfBits a b) = a := by
  cases a <;> cases b <;> rfl

@[simp] lemma zBit_pauliOfBits (a b : Bool) : zBit (pauliOfBits a b) = b := by
  cases a <;> cases b <;> rfl

/-- The n-qubit Pauli operator encoded by a bitmask: X bit of qubit `i` = bit `i`,
    Z bit = bit `n + i`. -/
def opOfMask (n m : ℕ) : NQubitPauliOperator n :=
  fun i => pauliOfBits (m.testBit i) (m.testBit (n + i))

/-- The phase-zero n-qubit Pauli group element encoded by a bitmask. -/
def elemOfMask (n m : ℕ) : NQubitPauliGroupElement n := ⟨0, opOfMask n m⟩

lemma symplecticBit_opOfMask (n m c : ℕ) (hc : c < n + n) :
    symplecticBit (opOfMask n m) c = m.testBit c := by
  unfold symplecticBit opOfMask
  by_cases h : c < n
  · rw [dif_pos h, xBit_pauliOfBits]
  · have h' : c - n < n := by omega
    rw [dif_neg h, dif_pos h', zBit_pauliOfBits]
    show m.testBit (n + (c - n)) = m.testBit c
    rw [Nat.add_sub_cancel' (by omega)]

/-- **Bridge 1.** QECLean's packed symplectic row of `opOfMask n m` is `m` itself
    (for `m < 2^(2n)`). -/
theorem rowMask_opOfMask (n m : ℕ) (hm : m < 2 ^ (n + n)) : rowMask (opOfMask n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [rowMask, testBit_ofBitsFrom, zero_add]
  by_cases hi : i < n + n
  · rw [decide_eq_true hi, Bool.true_and, symplecticBit_opOfMask n m i hi]
  · rw [decide_eq_false hi, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega)
      (by omega)))).symm

/-- **Bridge 2.** QECLean's symplectic vector of `opOfMask n m` reads the bits of `m`. -/
theorem toSymplectic_opOfMask (n m : ℕ) (c : Fin (n + n)) :
    NQubitPauliOperator.toSymplectic (opOfMask n m) c = if m.testBit c then 1 else 0 := by
  rw [toSymplectic_eq_ite, rowMask, testBit_ofBitsFrom, zero_add, decide_eq_true c.isLt,
    Bool.true_and, symplecticBit_opOfMask n m c c.isLt]

/-- Every QECLean operator is `opOfMask` of its `rowMask`. -/
theorem opOfMask_rowMask (n : ℕ) (op : NQubitPauliOperator n) :
    opOfMask n (rowMask op) = op := by
  apply NQubitPauliOperator.toSymplectic_injective
  funext c
  rw [toSymplectic_opOfMask, toSymplectic_eq_ite]

/-! ## Commutation: one parity of an AND -/

/-- Symplectic product of two masks as a parity (`true` = anticommute):
    parity of `(x_u ∧ z_v) ⊕ (z_u ∧ x_v)` over the `n` qubits. Raw `Nat` functions, so the
    kernel runs it on GMP numbers. -/
def sympB (n u v : ℕ) : Bool :=
  parityLow n (Nat.xor (Nat.land u (Nat.shiftRight v n)) (Nat.land (Nat.shiftRight u n) v))

lemma symplecticProductSingle_pauliOfBits (a b c d : Bool) :
    PauliOperator.symplecticProductSingle (pauliOfBits a b) (pauliOfBits c d) =
      if xor (a && d) (b && c) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Bridge 3.** The bitmask parity is QECLean's symplectic inner product. -/
theorem symplecticInner_opOfMask (n u v : ℕ) :
    NQubitPauliOperator.symplecticInner (opOfMask n u) (opOfMask n v) =
      if sympB n u v then 1 else 0 := by
  rw [sympB, ite_parityLow, NQubitPauliOperator.symplecticInner, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [opOfMask, opOfMask, symplecticProductSingle_pauliOfBits]
  change _ = if ((u &&& v >>> n) ^^^ (u >>> n &&& v)).testBit i then _ else _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]

/-- **Bridge 4.** Two mask-encoded Pauli group elements commute (QECLean multiplication)
    iff the bitmask parity is `false`. -/
theorem commute_iff_sympB (n u v : ℕ) (j k : Fin 4) :
    (⟨j, opOfMask n u⟩ : NQubitPauliGroupElement n) * ⟨k, opOfMask n v⟩ =
      ⟨k, opOfMask n v⟩ * ⟨j, opOfMask n u⟩ ↔ sympB n u v = false := by
  rw [NQubitPauliOperator.commutes_iff_symplectic_inner_zero]
  change NQubitPauliOperator.symplecticInner (opOfMask n u) (opOfMask n v) = 0 ↔ _
  rw [symplecticInner_opOfMask]
  cases sympB n u v <;> simp

/-- A bitmask check of pairwise commutation (raw `List.rec`, kernel-friendly). -/
def allCommuteB (n : ℕ) (us : List ℕ) : Bool :=
  us.all fun u => us.all fun v => !sympB n u v

/-- **Bridge 5.** If the bitmask check passes, the QECLean elements pairwise commute. -/
theorem pairwise_commute_of_allCommuteB (n : ℕ) (us : List ℕ) (h : allCommuteB n us = true) :
    ∀ g ∈ us.map (elemOfMask n), ∀ g' ∈ us.map (elemOfMask n), g * g' = g' * g := by
  intro g hg g' hg'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg'
  rw [allCommuteB, List.all_eq_true] at h
  have := List.all_eq_true.mp (h u hu) v hv
  exact (commute_iff_sympB n u v 0 0).mpr (by simpa using this)

end HappyQEC
