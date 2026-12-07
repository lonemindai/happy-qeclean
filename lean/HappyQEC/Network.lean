/-
  HappyQEC/Network.lean — what the contraction certificate means, and the RT headline tied to it.

  `contracted_zero_syndrome` (Contracted.lean) is a kernel-run bitmask check. This module turns
  it into linear algebra over 𝔽₂ on QECLean's symplectic vectors:

  * a tile row (`tileRows`, 13 tiles × the 6 generators of HaPPY eq. (A.5), `gens513`) is a
    120-bit vector: bits `0..83` are its QECLean symplectic vector on the 42 boundary qubits
    (X at `b`, Z at `42 + b`), bits `84..119` its syndrome on the 18 contracted internal edges
    (whether the X / Z parts on the two ends of the edge differ);
  * `contracted_from_tiles`: each of the 42 boundary generators, as a 120-bit vector, lies in
    the 𝔽₂-span of the 78 tile rows (it is a product of tile stabilizers, up to phase), its
    syndrome coordinates are all zero (the product agrees on both ends of every internal edge),
    and its first 84 coordinates are QECLean's `toSymplectic` of the generator.
  * `happy_rt`: the RT headline together with the facts that fix what `presentation` is: the
    network data is a gluing (`LegsPartition`), the tile rows are the `gens513` generators placed
    on the tiles bit by bit (`TileRowsLayout`), and its generators are these 42 tile products.

  Not proved (gap ledger, item N): that zero-syndrome products of tile stabilizers, restricted
  to the boundary, stabilize the state obtained by contracting the tile tensors along the
  internal edges. That is the stabilizer-contraction rule of HaPPY §4 / App. A; QECLean has no
  tensor contraction or partial inner product at this pin, so the rule is not stated in Lean.
-/
import HappyQEC.Contracted
import HappyQEC.RTAll

namespace HappyQEC

open Quantum HappyQEC.Data HappyQEC.MinCut

lemma vecOf_eq_zero_of_lt (k m : ℕ) (hm : m < 2 ^ 84) (c : Fin k) (hc : 84 ≤ (c : ℕ)) :
    vecOf k m c = 0 := by
  have : m.testBit c = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hc))
  simp [vecOf, this]

lemma exists_mem_zip {α β : Type} :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length → ∀ a ∈ l1, ∃ b, (a, b) ∈ l1.zip l2
  | [], _, _, a, ha => absurd ha (List.not_mem_nil)
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip xs ys (by simpa using h) a ha'
      exact ⟨b, by simp [hb]⟩

/-- **Network geometry is a gluing.** Every leg `(t, l)` of the 13 six-leg tiles occurs exactly
    once among the 42 boundary legs and the 2 × 18 ends of the internal edges (78 = 42 + 36). -/
def LegsPartition : Prop :=
    (boundary ++ internal.flatMap (fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)])).length = 78 ∧
    ∀ t < 13, ∀ l < 6,
      (boundary ++ internal.flatMap (fun q => [(q.1, q.2.1), (q.2.2.1, q.2.2.2)])).count (t, l) = 1

theorem legs_partition : LegsPartition := by
  unfold LegsPartition; decide +kernel

/-- **Tile-row layout, bit by bit.** Row `6t + j` of `tileRows` is generator `j` of `gens513`
    (HaPPY eq. (A.5), tied to QECLean's `fiveQubitCode` by `tile_matches_fiveQubit`) placed on
    tile `t`: boundary bit `b` (X) and `42 + b` (Z) carry the generator's X / Z bit on the leg of
    boundary position `b` when that leg belongs to tile `t`, else 0; syndrome bit `84 + 2k`
    (`85 + 2k`) is the XOR of the X (Z) bits of the generator on the two ends of internal edge `k`
    that lie on tile `t`. -/
def TileRowsLayout : Prop :=
    tileRows.length = 78 ∧
    ∀ t < 13, ∀ j < 6,
      (∀ b < 42,
        (tileRows.getD (6 * t + j) 0).testBit b =
          ((boundary.getD b (0, 0)).1 == t &&
            (gens513.getD j (0, 0)).1.testBit (boundary.getD b (0, 0)).2) ∧
        (tileRows.getD (6 * t + j) 0).testBit (42 + b) =
          ((boundary.getD b (0, 0)).1 == t &&
            (gens513.getD j (0, 0)).2.testBit (boundary.getD b (0, 0)).2)) ∧
      (∀ k < 18,
        (tileRows.getD (6 * t + j) 0).testBit (84 + 2 * k) =
          (((internal.getD k (0, 0, 0, 0)).1 == t &&
              (gens513.getD j (0, 0)).1.testBit (internal.getD k (0, 0, 0, 0)).2.1) ^^
            ((internal.getD k (0, 0, 0, 0)).2.2.1 == t &&
              (gens513.getD j (0, 0)).1.testBit (internal.getD k (0, 0, 0, 0)).2.2.2)) ∧
        (tileRows.getD (6 * t + j) 0).testBit (85 + 2 * k) =
          (((internal.getD k (0, 0, 0, 0)).1 == t &&
              (gens513.getD j (0, 0)).2.testBit (internal.getD k (0, 0, 0, 0)).2.1) ^^
            ((internal.getD k (0, 0, 0, 0)).2.2.1 == t &&
              (gens513.getD j (0, 0)).2.testBit (internal.getD k (0, 0, 0, 0)).2.2.2))) ∧
      (tileRows.getD (6 * t + j) 0) < 2 ^ 120

theorem tileRows_layout : TileRowsLayout := by
  unfold TileRowsLayout; decide +kernel

/-- **Meaning of the contraction certificate.** Every boundary generator `m` of the contracted
    network is, as a 120-bit vector over 𝔽₂, a sum (product of Paulis, up to phase) of tile
    rows; its 36 syndrome coordinates vanish; and its 84 boundary coordinates are QECLean's
    symplectic vector of the generator `elemOfMask 42 m`. -/
theorem contracted_from_tiles :
    ∀ m ∈ contractedMasks,
      vecOf 120 m ∈ Submodule.span (ZMod 2) (vecOf 120 '' {x | x ∈ tileRows}) ∧
      (∀ c : Fin 120, 84 ≤ (c : ℕ) → vecOf 120 m c = 0) ∧
      (∀ c : Fin (42 + 42),
        NQubitPauliOperator.toSymplectic (elemOfMask 42 m).operators c =
          vecOf 120 m ⟨c, by omega⟩) := by
  intro m hm
  obtain ⟨hl1, hl2, hall⟩ := contracted_zero_syndrome
  obtain ⟨sub, hz⟩ := exists_mem_zip contractedMasks contractedSubsets (by rw [hl1, hl2]) m hm
  have hp := List.all_eq_true.mp hall _ hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨heq, hlt⟩ := hp
  have heq' : xorPos tileRows sub = m := Nat.eq_of_beq_eq_true heq
  refine ⟨?_, vecOf_eq_zero_of_lt 120 _ hlt, fun c => ?_⟩
  · rw [← heq']; exact vecOf_xorPos_mem 120 tileRows _
  · rw [show (elemOfMask 42 m).operators = opOfMask 42 m from rfl, toSymplectic_opOfMask]
    rfl

/-- **Headline (Bar 4), RT tied to the network.** The network data glues every tile leg once,
    the tile rows are the [[5,1,3]] tile generators placed bit by bit, the QECLean presentation
    `presentation` has as generators exactly the 42 tile products of `contracted_from_tiles` (each a zero-syndrome
    product of HaPPY tile stabilizers), and for every contiguous boundary region its stabilizer
    entropy equals the minimum cut of the 13-tile network. -/
theorem happy_rt :
    LegsPartition ∧ TileRowsLayout ∧
    presentation.generatorsList = contractedMasks.map (elemOfMask 42) ∧
    (∀ m ∈ contractedMasks,
      vecOf 120 m ∈ Submodule.span (ZMod 2) (vecOf 120 '' {x | x ∈ tileRows}) ∧
      (∀ c : Fin 120, 84 ≤ (c : ℕ) → vecOf 120 m c = 0)) ∧
    (∀ s < 42, ∀ len, 0 < len → len < 42 →
      IsMinCut (interval s len)
        (stabEntropy presentation.toCode.toStabilizerGroup (regionOf (interval s len)))) :=
  ⟨legs_partition, tileRows_layout, rfl, fun m hm => ⟨(contracted_from_tiles m hm).1, (contracted_from_tiles m hm).2.1⟩,
    rt_all_contiguous⟩

end HappyQEC
