/-
  HappyQEC/Contracted.lean — the contracted 13-tensor network as a QECLean stabilizer state.

  The first-round version computed the boundary stabilizer by an unproved elimination. Here the 42
  boundary generators are explicit data (`Data.contractedMasks`, proposed by
  tools/happy_qec_gen.py) and everything about them is re-checked by the kernel:

  * `contracted_zero_syndrome` — each generator is the product of a listed set of tile
    stabilizers (13 tiles × the 6 generators of HaPPY eq. A.5) whose Paulis agree on both ends
    of every one of the 18 contracted internal edges (zero syndrome), restricted to the boundary;
  * `presentation : Presentation 42 0` — QECLean's own notion of a stabilizer presentation:
    pairwise commuting (bitmask check + Bridge 5), check-matrix rows linearly independent
    (QECLean's `RankCertificate.check` on the bitmasks, + Bridge 2), phases zero.
    So `presentation.toCode : StabilizerCode 42 0` — a pure 42-qubit stabilizer state.
-/
import HappyQEC.Entropy
import HappyQEC.Data

set_option maxRecDepth 100000

namespace HappyQEC

open Quantum Quantum.RankCertificate Quantum.NQubitPauliGroupElement HappyQEC.Data

/-! ## Generic: lists of mask-encoded generators -/

/-- **Bridge 6.** The QECLean check matrix of a list of mask-encoded elements is the
    bitmask matrix of the masks. -/
theorem checkMatrix_map_elemOfMask (n : ℕ) (us : List ℕ)
    (i : Fin (us.map (elemOfMask n)).length) (c : Fin (n + n)) :
    checkMatrix (us.map (elemOfMask n)) i c = if (us.getD i 0).testBit c then 1 else 0 := by
  have hi : (i : ℕ) < us.length := by simpa using i.isLt
  simp only [checkMatrix, List.get_eq_getElem, List.getElem_map, elemOfMask]
  rw [toSymplectic_opOfMask, List.getD_eq_getElem _ _ hi]

/-- **Bridge 7.** QECLean's right-inverse check on the masks gives QECLean's
    `rowsLinearIndependent` for the elements. -/
theorem rowsLinearIndependent_of_check (n : ℕ) (us bs : List ℕ)
    (h : check (n + n) us bs = true) : rowsLinearIndependent (us.map (elemOfMask n)) :=
  linearIndependent_rows_of_mul_eq_one _ _
    (mul_certMatrix_eq_one _ us bs (by simp) (checkMatrix_map_elemOfMask n us) h)

lemma allPhaseZero_map_elemOfMask (n : ℕ) (us : List ℕ) :
    NQubitPauliGroupElement.AllPhaseZero (us.map (elemOfMask n)) := by
  intro g hg
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hg
  rfl

/-! ## The tile rows (QECLean layout + syndrome bits) -/

def nthD {α : Type} (l : List α) (d : α) (i : ℕ) : α := l.getD i d

/-- bit `i` of `x` as `0/1` -/
def bitN (x i : ℕ) : ℕ := (x >>> i) % 2

/-- The six generators S'₁..S'₆ of HaPPY eq. (A.5) as (X-mask, Z-mask) over the 6 legs:
    XZZXI⊗I, IXZZX⊗I, XIXZZ⊗I, ZXIXZ⊗I, XXXXXX, ZZZZZZ. -/
def gens513 : List (ℕ × ℕ) := [(9, 6), (18, 12), (5, 24), (10, 17), (63, 0), (0, 63)]

/-- boundary part of tile `t`'s generator `g`: X on boundary leg `b` at bit `b`,
    Z at bit `42 + b` (QECLean's `rowMask` layout on the 42 boundary qubits) -/
def bdyRow (t : ℕ) (g : ℕ × ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun b ih => ih |||
    (if (nthD boundary (0, 0) b).1 == t then
      (bitN g.1 (nthD boundary (0, 0) b).2 <<< b) |||
      (bitN g.2 (nthD boundary (0, 0) b).2 <<< (42 + b))
     else 0)) 42

/-- syndrome part: bit `84 + 2k` (`85 + 2k`) = whether the X (Z) parts on the two ends of
    internal edge `k` differ -/
def synRow (t : ℕ) (g : ℕ × ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih =>
    let q := nthD internal (0, 0, 0, 0) k
    ih |||
    (((if q.1 == t then bitN g.1 q.2.1 else 0) ^^^ (if q.2.2.1 == t then bitN g.1 q.2.2.2 else 0))
        <<< (84 + 2 * k)) |||
    (((if q.1 == t then bitN g.2 q.2.1 else 0) ^^^ (if q.2.2.1 == t then bitN g.2 q.2.2.2 else 0))
        <<< (85 + 2 * k))) 18

/-- the 78 tile generators (tile `t`, generator `j` at index `6t + j`) -/
def tileRows : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun t ih => ih ++ gens513.map (fun g => synRow t g ||| bdyRow t g)) 13

/-- **Contraction certificate.** Every contracted generator is the XOR (product up to phase)
    of the tile generators listed in its subset mask, and that product has zero syndrome on
    all 18 internal edges (the mask is `< 2^84`, so the syndrome bits `84..119` vanish). -/
theorem contracted_zero_syndrome :
    contractedMasks.length = 42 ∧ contractedSubsets.length = 42 ∧
    (contractedMasks.zip contractedSubsets).all
      (fun p => Nat.beq (xorPos tileRows p.2) p.1 && decide (p.1 < 2 ^ 84)) = true := by
  decide +kernel

/-! ## The QECLean presentation -/

/-- the 42 boundary generators as QECLean Pauli group elements (phase `+1`) -/
def contractedGens : List (NQubitPauliGroupElement 42) := contractedMasks.map (elemOfMask 42)

/-- the right-inverse certificate proposed by the (untrusted) elimination -/
def contractedCert : List ℕ := (rankCertGen contractedMasks).2.1

theorem contracted_commute : allCommuteB 42 contractedMasks = true := by decide +kernel

theorem contracted_check : check (42 + 42) contractedMasks contractedCert = true := by
  decide +kernel

/-- **The contracted network state as a QECLean `[[42, 0]]` presentation.** -/
def presentation : StabilizerGroup.StabilizerCode.Presentation 42 0 where
  hk := Nat.zero_le _
  generatorsList := contractedGens
  generators_length := by simp [contractedGens]; decide +kernel
  generators_phaseZero := allPhaseZero_map_elemOfMask 42 contractedMasks
  generators_independent := rowsLinearIndependent_of_check 42 contractedMasks contractedCert
    contracted_check
  generators_commute := pairwise_commute_of_allCommuteB 42 contractedMasks contracted_commute

/-- the boundary stabilizer state, as a QECLean stabilizer code with `k = 0` -/
noncomputable def boundaryCode : StabilizerGroup.StabilizerCode 42 0 := presentation.toCode

end HappyQEC
