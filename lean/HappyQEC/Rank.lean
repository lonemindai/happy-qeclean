/-
  HappyQEC/Rank.lean — a certified GF(2) rank (gap 3b).

  The first-round version computed ranks with an unproved Gaussian elimination. Here the rank of a
  bitmask matrix is *certified*: an untrusted elimination (`rankCertGen`, evaluated by the
  kernel but never trusted) proposes
    * `sel`    — indices of `r` rows,
    * `bs`     — a right inverse of those rows (QECLean's `RankCertificate.check`), and
    * `coeffs` — for every row, which selected rows XOR to it;
  and `rankCheck` verifies all three. `rank_ofRows_of_rankCheck` proves that a passing check
  gives mathlib's `Matrix.rank` exactly: right inverse ⇒ the `r` selected rows are independent
  (rank ≥ r); every row a combination of them ⇒ rank ≤ r.
-/
import HappyQEC.Bitmask

namespace HappyQEC

open Quantum Quantum.RankCertificate Module

/-! ## Bitmask matrices over 𝔽₂ -/

/-- the vector of `𝔽₂^k` whose entries are the low `k` bits of `x` -/
def vecOf (k x : ℕ) : Fin k → ZMod 2 := fun c => if x.testBit c then 1 else 0

/-- the `m × k` matrix over `𝔽₂` whose row `i` is the bitmask `rows.getD i 0` -/
def ofRows (m k : ℕ) (rows : List ℕ) : Matrix (Fin m) (Fin k) (ZMod 2) :=
  fun i c => if (rows.getD i 0).testBit c then 1 else 0

lemma vecOf_xor (k x y : ℕ) : vecOf k (x ^^^ y) = vecOf k x + vecOf k y := by
  funext c
  simp only [vecOf, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit c <;> cases y.testBit c <;> decide

lemma vecOf_zero (k : ℕ) : vecOf k 0 = 0 := by
  funext c; simp [vecOf]

/-- XOR of the entries of `L` at the positions set in `c` -/
def xorPos : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: L, c => Nat.xor (if c.testBit 0 then r else 0) (xorPos L (c / 2))

lemma vecOf_xorPos_mem (k : ℕ) :
    ∀ (L : List ℕ) (c : ℕ),
      vecOf k (xorPos L c) ∈ Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ L})
  | [], _ => by rw [xorPos, vecOf_zero]; exact zero_mem _
  | r :: L, c => by
    rw [xorPos]
    change vecOf k ((if c.testBit 0 then r else 0) ^^^ xorPos L (c / 2)) ∈ _
    rw [vecOf_xor]
    refine add_mem ?_ ?_
    · split_ifs
      · exact Submodule.subset_span ⟨r, List.mem_cons_self .., rfl⟩
      · rw [vecOf_zero]; exact zero_mem _
    · refine Submodule.span_mono ?_ (vecOf_xorPos_mem k L (c / 2))
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

lemma range_ofRows_row (k : ℕ) (rows : List ℕ) :
    Set.range (ofRows rows.length k rows).row = vecOf k '' {x | x ∈ rows} := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨rows[i.val], List.getElem_mem _, ?_⟩
    funext c
    simp [ofRows, vecOf, Matrix.row]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨i, hi⟩, ?_⟩
    funext c
    simp [ofRows, vecOf, Matrix.row, List.getElem?_eq_getElem hi]

/-! ## The certificate check -/

/-- **The rank certificate check** (all `Bool`, raw `Nat` arithmetic):
    the selected indices are in range, the selected rows have a right inverse `bs`
    (QECLean `RankCertificate.check`), and row `i` equals the XOR of the selected rows at the
    positions set in `coeffs[i]`. -/
def rankCheck (k : ℕ) (rows sel bs coeffs : List ℕ) : Bool :=
  sel.all (fun i => decide (i < rows.length)) &&
  check k (sel.map (rows.getD · 0)) bs &&
  Nat.beq coeffs.length rows.length &&
  (rows.zip coeffs).all (fun p => Nat.beq p.1 (xorPos (sel.map (rows.getD · 0)) p.2))

/-- **Soundness (gap 3b closed).** A passing `rankCheck` determines mathlib's `Matrix.rank`
    of the bitmask matrix: it is the number of selected rows. -/
theorem rank_ofRows_of_rankCheck (k : ℕ) (rows sel bs coeffs : List ℕ)
    (h : rankCheck k rows sel bs coeffs = true) :
    (ofRows rows.length k rows).rank = sel.length := by
  simp only [rankCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsel, hchk⟩, hlen⟩, hspan⟩ := h
  have hlen := Nat.eq_of_beq_eq_true hlen
  set S := sel.map (rows.getD · 0) with hS
  -- the selected rows are independent: QECLean's right-inverse certificate
  have hLI : LinearIndependent (ZMod 2) (ofRows S.length k S).row := by
    have hM := mul_certMatrix_eq_one (ofRows S.length k S) S bs rfl (fun i c => rfl) hchk
    exact linearIndependent_rows_of_mul_eq_one _ _ hM
  have hW : finrank (ZMod 2) (Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ S})) = sel.length := by
    rw [← range_ofRows_row, finrank_span_eq_card hLI, Fintype.card_fin, hS, List.length_map]
  -- the two spans agree
  have hle1 : Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ S}) ≤
      Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ rows}) := by
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, by rw [List.getD_eq_getElem _ _ (hsel i hi)]; exact List.getElem_mem _, rfl⟩
  have hle2 : Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ rows}) ≤
      Submodule.span (ZMod 2) (vecOf k '' {x | x ∈ S}) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < (rows.zip coeffs).length := by simp [List.length_zip, hlen, hi]
    have := Nat.eq_of_beq_eq_true (hspan _ (List.getElem_mem hi'))
    rw [List.getElem_zip] at this
    simp only at this
    rw [this]
    exact vecOf_xorPos_mem k S _
  rw [Matrix.rank_eq_finrank_span_row, range_ofRows_row, le_antisymm hle2 hle1, hW]

/-! ## The untrusted certificate generator (evaluated by the kernel, never trusted) -/

/-- reduce `(v, c)` by a fully reduced basis of `(pivot, vector, combination)` -/
def reduceBasis (bas : List (ℕ × ℕ × ℕ)) (v c : ℕ) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun v c => (v, c))
    (fun b _ ih v c =>
      if Nat.testBit v b.1 then ih (Nat.xor v b.2.1) (Nat.xor c b.2.2) else ih v c) bas v c

/-- clear pivot `p` (vector `v`, combination `c`) from every basis vector -/
def clearPivot (bas : List (ℕ × ℕ × ℕ)) (p v c : ℕ) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun b _ ih => (if Nat.testBit b.2.1 p then (b.1, Nat.xor b.2.1 v, Nat.xor b.2.2 c)
      else b) :: ih) bas

/-- Gauss–Jordan with tracking. State: (basis, #selected, selected (reversed),
    coefficients (reversed)). Combinations are over *positions* in the selected list. -/
def gjStep (st : List (ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ) (iv : ℕ × ℕ) :
    List (ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ :=
  let (bas, q, sel, co) := st
  let rc := reduceBasis bas iv.2 0
  if Nat.beq rc.1 0 then (bas, q, sel, rc.2 :: co)
  else
    let c' := Nat.xor rc.2 (Nat.shiftLeft 1 q)
    let p := Nat.log2 rc.1
    ((p, rc.1, c') :: clearPivot bas p rc.1 c', q + 1, iv.1 :: sel, Nat.shiftLeft 1 q :: co)

def gjRun (rows : List ℕ) : List (ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ :=
  (rows.zipIdx.map (fun p => (p.2, p.1))).foldl gjStep ([], 0, [], [])

/-- right-inverse column `q`: the pivots of the basis vectors whose combination uses `q` -/
def bsCol (bas : List (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun b _ ih => if Nat.testBit b.2.2 q then Nat.lor ih (Nat.shiftLeft 1 b.1) else ih) bas

/-- the proposed certificate `(sel, bs, coeffs)` -/
def rankCertGen (rows : List ℕ) : List ℕ × List ℕ × List ℕ :=
  let (bas, q, sel, co) := gjRun rows
  (sel.reverse, (List.range q).map (bsCol bas), co.reverse)

/-- certified rank: the check runs on the generated certificate -/
def certRankB (k : ℕ) (rows : List ℕ) (r : ℕ) : Bool :=
  let c := rankCertGen rows
  Nat.beq c.1.length r && rankCheck k rows c.1 c.2.1 c.2.2

theorem rank_of_certRankB (k : ℕ) (rows : List ℕ) (r : ℕ) (h : certRankB k rows r = true) :
    (ofRows rows.length k rows).rank = r := by
  simp only [certRankB, Bool.and_eq_true] at h
  rw [rank_ofRows_of_rankCheck k rows _ _ _ h.2, Nat.eq_of_beq_eq_true h.1]

end HappyQEC
