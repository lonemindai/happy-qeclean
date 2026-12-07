/-
  HappyQEC/HappyState.lean — the contracted HaPPY boundary state itself (gap N, concrete part).

  * `T513v` — the six-leg [[5,1,3]] tile tensor of HaPPY eq. (A.5) (`Tile.T513`) on bit vectors.
  * `role` — the network: each of the 78 tile legs `(t, l)` is boundary leg `b` (`inl b`) or an
    end of internal edge `k` (`inr k`); `role_spec` ties it to the parent's `boundary` and
    `internal` data.
  * `Psi` — the 13-tile product tensor; `psiH = contract role Psi` — **the HaPPY boundary state**:
    the tiles contracted along the 18 internal edges.
  * `MaskOK sub m neg` — a kernel-checkable certificate for one boundary generator: the product
    (in order, signs tracked) of the tile stabilizers selected by `sub` has X-part constant and
    Z-part even on every internal edge, restricts on the boundary to the mask `m`, and its
    sign times the `Y`-phase is `-1` exactly when `neg`.
  * `maskOK_fixes`: a certificate gives `(sgnElem neg m).toMatrix *ᵥ vecH = vecH` in QECLean's
    terms, where `sgnElem neg m` is the QECLean Pauli group element of mask `m` with phase `-1`
    if `neg`, else `+1`. The bridge for masks with `Y` factors is `mulVec_opOfMask_all`.
-/
import HappyQEC.TN
import HappyQEC.Tile

set_option maxRecDepth 100000

namespace HappyQEC.HappyState

open HappyQEC HappyQEC.TN HappyQEC.Data Quantum Matrix

/-! ## The tile tensor and its six generators as bit vectors -/

/-- the tile tensor `T513` on 6-bit vectors (`encB` is the parent's bit packing) -/
def T513v : (Fin 6 → Fin 2) → ℤ := fun a => Tile.T513 (Tile.encB 6 a)

/-- X-part of tile generator `j` (HaPPY eq. A.5, `gens513`) -/
def gx (j : Fin 6) : Fin 6 → Fin 2 := fun l => if (gens513.getD j (0, 0)).1.testBit l then 1 else 0
/-- Z-part of tile generator `j` -/
def gz (j : Fin 6) : Fin 6 → Fin 2 := fun l => if (gens513.getD j (0, 0)).2.testBit l then 1 else 0

theorem tile_fixed_pt : ∀ j : Fin 6, ∀ a : Fin 6 → Fin 2,
    chi (dot (gz j) a) * T513v (a + gx j) = T513v a := by
  decide +kernel

/-- each of the six tile generators fixes the tile tensor -/
theorem tile_fixed (j : Fin 6) : W (gx j) (gz j) T513v = T513v :=
  funext fun a => tile_fixed_pt j a

/-! ## The network -/

/-- leg `6t + l` ↦ boundary position `b` (code `b < 42`) or internal edge `k` (code `42 + k`) -/
def roleCode : ℕ := 15562484809992930529590585035241991447126088141039595251977241421073483590919980060082502596057997908893684951870581386690075625680727301247401278320006070865659891314819988912044205943594

/-- the role of tile leg `(t, l)`: boundary leg or end of an internal edge -/
def role (p : Fin 13 × Fin 6) : Fin 42 ⊕ Fin 18 :=
  let c := (roleCode >>> (8 * (6 * p.1.val + p.2.val))) % 256
  if h : c < 42 then .inl ⟨c, h⟩ else .inr ⟨(c - 42) % 18, Nat.mod_lt _ (by norm_num)⟩

/-- the tile leg of boundary position `b` (parent data `boundary`) -/
def legB (b : Fin 42) : Fin 13 × Fin 6 :=
  (⟨(boundary.getD b (0, 0)).1 % 13, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(boundary.getD b (0, 0)).2 % 6, Nat.mod_lt _ (by norm_num)⟩)
/-- first end of internal edge `k` (parent data `internal`) -/
def legE1 (k : Fin 18) : Fin 13 × Fin 6 :=
  (⟨(internal.getD k (0, 0, 0, 0)).1 % 13, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(internal.getD k (0, 0, 0, 0)).2.1 % 6, Nat.mod_lt _ (by norm_num)⟩)
/-- second end of internal edge `k` -/
def legE2 (k : Fin 18) : Fin 13 × Fin 6 :=
  (⟨(internal.getD k (0, 0, 0, 0)).2.2.1 % 13, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(internal.getD k (0, 0, 0, 0)).2.2.2 % 6, Nat.mod_lt _ (by norm_num)⟩)

/-- **`role` is the parent's network.** Boundary position `b` is the leg `boundary[b]`, both
    ends of internal edge `k` (`internal[k]`) are edge `k`, the two ends are different legs,
    and the data needed no reduction mod 13 / mod 6. With `legs_partition` (every leg occurs
    exactly once in that data) this fixes `role` on all 78 legs. -/
theorem role_spec :
    (∀ b : Fin 42, role (legB b) = .inl b ∧
      (boundary.getD b (0, 0)).1 < 13 ∧ (boundary.getD b (0, 0)).2 < 6) ∧
    (∀ k : Fin 18, role (legE1 k) = .inr k ∧ role (legE2 k) = .inr k ∧ legE1 k ≠ legE2 k ∧
      (internal.getD k (0, 0, 0, 0)).1 < 13 ∧ (internal.getD k (0, 0, 0, 0)).2.1 < 6 ∧
      (internal.getD k (0, 0, 0, 0)).2.2.1 < 13 ∧ (internal.getD k (0, 0, 0, 0)).2.2.2 < 6) := by
  decide +kernel

/-- the product of the 13 tile tensors (legs `Fin 13 × Fin 6`) -/
def Psi : (Fin 13 × Fin 6 → Fin 2) → ℤ := prodTensor (fun _ : Fin 13 => T513v)

/-- **The HaPPY boundary state**: the 13 tiles contracted along the 18 internal edges
    (unnormalised; integer entries). -/
def psiH : (Fin 42 → Fin 2) → ℤ := contract role Psi

/-- the same state as a QECLean 42-qubit vector -/
noncomputable def vecH : NQubitBasis 42 → ℂ := fun y => (psiH y : ℂ)

/-! ## Products of tile stabilizers -/

/-- the tile stabilizers selected by the bits of `sub` (row `p` = tile `p / 6`, generator
    `p % 6`, the parent's `tileRows` order), as Paulis on the 78 legs -/
def rowsOf (sub : ℕ) : List ((Fin 13 × Fin 6 → Fin 2) × (Fin 13 × Fin 6 → Fin 2)) :=
  ((List.range 78).filter (fun p => sub.testBit p)).map (fun p =>
    (emb (⟨p / 6 % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13) (gx ⟨p % 6, Nat.mod_lt _ (by norm_num)⟩),
     emb (⟨p / 6 % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13) (gz ⟨p % 6, Nat.mod_lt _ (by norm_num)⟩)))

theorem rowsOf_fix (sub : ℕ) : ∀ r ∈ rowsOf sub, W r.1 r.2 Psi = Psi := by
  intro r hr
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
  exact W_emb_prodTensor _ _ _ _ (tile_fixed _)

/-- X-part of a 42-qubit mask -/
def xOf (m : ℕ) : Fin 42 → Fin 2 := fun b => if m.testBit b then 1 else 0
/-- Z-part of a 42-qubit mask -/
def zOf (m : ℕ) : Fin 42 → Fin 2 := fun b => if m.testBit (42 + b) then 1 else 0
/-- number of `Y` factors of a 42-qubit mask -/
def nY (m : ℕ) : ℕ := (Finset.univ.filter (fun i : Fin 42 => m.testBit i = true ∧ m.testBit (42 + i) = true)).card

/-- **Certificate for one boundary generator.** -/
def MaskOK (sub m : ℕ) (neg : Bool) : Prop :=
  (∀ p, (foldRows (rowsOf sub)).2.1 p =
      assemble role (xOf m) (fun k => (foldRows (rowsOf sub)).2.1 (legE1 k)) p) ∧
  (∀ k, fiberSum role (foldRows (rowsOf sub)).2.2 (.inr k) = 0) ∧
  (∀ b, fiberSum role (foldRows (rowsOf sub)).2.2 (.inl b) = zOf m b) ∧
  nY m % 2 = 0 ∧
  (if neg then -1 else 1) * (-1) ^ (nY m / 2) * (foldRows (rowsOf sub)).1 = 1

instance (sub m : ℕ) (neg : Bool) : Decidable (MaskOK sub m neg) := by
  unfold MaskOK; infer_instance

/-! ## Bridge 10: QECLean's matrix of any mask (Y factors allowed) -/

lemma toMatrix_pauliOfBits_all (xb zb : Bool) (a b : Fin 2) :
    (pauliOfBits xb zb).toMatrix a b =
      if b = a + (if xb then 1 else 0) then
        (if xb = true ∧ zb = true then -Complex.I else 1) * (if zb = true ∧ a = 1 then -1 else 1)
      else 0 := by
  cases xb <;> cases zb <;> fin_cases a <;> fin_cases b <;>
    simp [pauliOfBits, PauliOperator.toMatrix, Xmat, Zmat, Ymat]

/-- **Bridge 10.** QECLean's matrix of a mask-encoded Pauli operator (any mask; `Y = −i·ZX`
    on each `Y` qubit) acts on a vector by a phased signed bit flip. -/
theorem mulVec_opOfMask_all (n m : ℕ) (v : NQubitBasis n → ℂ) (a : NQubitBasis n) :
    ((opOfMask n m).toMatrix *ᵥ v) a =
      (∏ i : Fin n, (if m.testBit i = true ∧ m.testBit (n + i) = true then -Complex.I else 1) *
        (if m.testBit (n + i) = true ∧ a i = 1 then (-1 : ℂ) else 1)) *
        v (fun i => a i + if m.testBit i then 1 else 0) := by
  have hrow : ∀ b : NQubitBasis n, (opOfMask n m).toMatrix a b =
      if b = (fun i => a i + if m.testBit i then 1 else 0) then
        ∏ i : Fin n, ((if m.testBit i = true ∧ m.testBit (n + i) = true then -Complex.I else 1) *
          (if m.testBit (n + i) = true ∧ a i = 1 then (-1 : ℂ) else 1)) else 0 := by
    intro b
    simp only [NQubitPauliOperator.toMatrix, opOfMask]
    simp_rw [toMatrix_pauliOfBits_all]
    rw [Finset.prod_ite_zero]
    congr 1
    simp only [Finset.mem_univ, true_implies, funext_iff]
  simp only [mulVec, dotProduct, hrow, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

lemma chi_sum {α : Type*} (s : Finset α) (f : α → Fin 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma prod_Y (m : ℕ) :
    ∏ i : Fin 42, (if m.testBit i = true ∧ m.testBit (42 + i) = true then -Complex.I else 1) =
      (-Complex.I) ^ nY m := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma prod_sign (m : ℕ) (a : NQubitBasis 42) :
    ∏ i : Fin 42, (if m.testBit (42 + i) = true ∧ a i = 1 then (-1 : ℂ) else 1) =
      ((chi (dot (zOf m) a) : ℤ) : ℂ) := by
  rw [dot, chi_sum, Int.cast_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold zOf
  generalize a i = c
  by_cases h : m.testBit (42 + i) = true <;> fin_cases c <;> simp [h, chi]

/-- the same bridge in W-form: `toMatrix *ᵥ v = (-i)^(#Y) · W x z v` -/
theorem mulVec_opOfMask_W (m : ℕ) (f : (Fin 42 → Fin 2) → ℤ) (a : NQubitBasis 42) :
    ((opOfMask 42 m).toMatrix *ᵥ (fun y => (f y : ℂ))) a =
      (-Complex.I) ^ nY m * ((W (xOf m) (zOf m) f a : ℤ) : ℂ) := by
  rw [mulVec_opOfMask_all, Finset.prod_mul_distrib, prod_Y m, prod_sign m a]
  simp only [W, Int.cast_mul]
  rw [mul_assoc]
  rfl

/-! ## A certificate gives a QECLean stabilizer of the contracted state -/

/-- the QECLean Pauli group element of mask `m` with sign `-1` if `neg`, else `+1` -/
def sgnElem (neg : Bool) (m : ℕ) : NQubitPauliGroupElement 42 :=
  ⟨if neg then 2 else 0, opOfMask 42 m⟩

lemma neg_I_pow_even (q : ℕ) : (-Complex.I) ^ (2 * q) = (-1) ^ q := by
  rw [pow_mul]; congr 1; rw [neg_sq, Complex.I_sq]

theorem maskOK_fixes (sub m : ℕ) (neg : Bool) (h : MaskOK sub m neg) :
    (sgnElem neg m).toMatrix *ᵥ vecH = vecH := by
  obtain ⟨hX, hZe, hZb, hY, hs⟩ := h
  set st := foldRows (rowsOf sub) with hst
  have hfix := fixes_foldRows Psi (rowsOf sub) (rowsOf_fix sub)
  rw [← hst] at hfix
  have hXeq : st.2.1 = assemble role (xOf m) (fun k => st.2.1 (legE1 k)) := funext hX
  rw [hXeq] at hfix
  have hc := contract_fixed role st.1 (xOf m) _ st.2.2 hZe Psi hfix
  have hZeq : (fun b => fiberSum role st.2.2 (Sum.inl b)) = zOf m := funext hZb
  rw [hZeq] at hc
  -- the sign: `e * st.1 = 1` with `e = ±1`, so `st.1 = e`
  set e : ℤ := (if neg then -1 else 1) * (-1) ^ (nY m / 2) with he
  have he2 : e * e = 1 := by
    rw [he]; cases neg <;> simp [← pow_add, ← two_mul, pow_mul]
  have hse : st.1 = e := by
    have : e * (e * st.1) = e := by rw [hs, mul_one]
    rwa [← mul_assoc, he2, one_mul] at this
  have hW : ∀ y, W (xOf m) (zOf m) psiH y = e * psiH y := by
    intro y
    have := hc y
    rw [hse] at this
    calc W (xOf m) (zOf m) psiH y = e * (e * W (xOf m) (zOf m) psiH y) := by
          rw [← mul_assoc, he2, one_mul]
      _ = e * psiH y := by
          change e * (e * W (xOf m) (zOf m) (contract role Psi) y) = e * contract role Psi y
          rw [this]
  funext a
  have hm : (sgnElem neg m).toMatrix =
      PauliGroupElement.phasePowerToComplex (if neg then 2 else 0) • (opOfMask 42 m).toMatrix := rfl
  rw [hm, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hv : vecH = fun y => (psiH y : ℂ) := rfl
  rw [hv, mulVec_opOfMask_W, hW a]
  obtain ⟨q, hq⟩ : ∃ q, nY m = 2 * q := ⟨nY m / 2, by omega⟩
  have hq2 : nY m / 2 = q := by omega
  rw [hq, neg_I_pow_even]
  rw [he, hq2]
  cases neg <;> simp <;> ring_nf <;> simp [pow_mul]
  all_goals rw [← pow_mul, mul_comm q 2, pow_mul, neg_one_sq, one_pow, mul_one]

end HappyQEC.HappyState
