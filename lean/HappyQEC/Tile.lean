/-
  HappyQEC/Tile.lean — the six-leg [[5,1,3]] tile: QECLean bridge and gap 3c (integer entries).

  * `tile_matches_fiveQubit`: the six tile generators of HaPPY eq. (A.5), as used in the
    contraction (`gens513`, decoded by `opOfMask`), are QECLean's `FiveQubit_5_1_3` stabilizers
    `g1..g4` (tensored with `I` on the bulk leg) and QECLean's `logicalX`, `logicalZ` (tensored
    with `X`, `Z` on the bulk leg). QECLean's `code_has_distance_three` is cited, not re-proved.
  * `T513_is_stabilizer_state`: the integer tensor `T513`, read as a QECLean 6-qubit vector, is
    nonzero and fixed by QECLean's matrix of each of the six tile generators (Bridge 9,
    `mulVec_opOfMask`, turns the fast integer check `T513_fixed_int` into that statement).
  * The integer-tensor perfectness checker of the first-round version (`Perfect`, `perfectB`,
    `T513_perfect`, `Bell3_not_perfect`), ported unchanged to this project.
  * Gap 3c, integer entries: `PerfectC` is HaPPY Definition 2 for **complex** tensors (Gram
    matrix `T†T` with complex conjugation, scale `c > 0` real). `perfectC_of_perfect` transfers
    the integer check to the complex definition, and `perfectC_smul` shows perfectness is
    invariant under any nonzero complex scale. Hence `T513_perfectC`: every nonzero complex
    multiple of the [[5,1,3]] tensor (in particular the normalised state) is perfect.
-/
import HappyQEC.Contracted
import HappyQEC.MinCut
import QEC.Stabilizer.Codes.Small.FiveQubit_5_1_3Logicals

set_option maxRecDepth 100000

namespace HappyQEC.Tile

open HappyQEC HappyQEC.MinCut Quantum Matrix

/-! ## Definition 2 of arXiv:1503.06237 -/

/-- Gram matrix of `T` viewed as a map from the legs in `A` to the legs outside `A`:
    `gram T n A a a' = Σ_b T(a,b) · T(a',b)`, the sum running over all configurations `b`
    of the complementary legs (`x` with `x &&& A = 0`), for configurations `a, a'` of `A`. -/
def gram (T : Nat → Int) (n A a a' : Nat) : Int :=
  sumBelow (2 ^ n) (fun x => if x &&& A = 0 then T (a ||| x) * T (a' ||| x) else 0)

/-- `T`, as a map from the legs `A` to the complementary legs, is proportional to an
    isometry: its Gram matrix (`Tᵀ T`, `T` real) is a positive multiple of the identity. -/
def IsometryUpToScale (T : Nat → Int) (n A : Nat) : Prop :=
  0 < gram T n A 0 0 ∧
  ∀ a < 2 ^ n, ∀ a' < 2 ^ n, a &&& A = a → a' &&& A = a' →
    gram T n A a a' = if a = a' then gram T n A 0 0 else 0

/-- **Perfect tensor** (HaPPY, Definition 2): for every bipartition of the `n` legs into `A`
    and its complement with `|A| ≤ |Aᶜ|`, `T` is proportional to an isometry from `A` to `Aᶜ`. -/
def Perfect (T : Nat → Int) (n : Nat) : Prop :=
  ∀ A < 2 ^ n, 2 * popc n A ≤ n → IsometryUpToScale T n A

/-! ## A Boolean checker and its soundness -/

def isoB (T : Nat → Int) (n A : Nat) : Bool :=
  decide (0 < gram T n A 0 0) &&
  allBelow (2 ^ n) (fun a => !(a &&& A == a) ||
    allBelow (2 ^ n) (fun a' => !(a' &&& A == a') ||
      decide (gram T n A a a' = if a = a' then gram T n A 0 0 else 0)))

def perfectB (T : Nat → Int) (n : Nat) : Bool :=
  allBelow (2 ^ n) (fun A => !decide (2 * popc n A ≤ n) || isoB T n A)

theorem isoB_sound (T : Nat → Int) (n A : Nat) (h : isoB T n A = true) :
    IsometryUpToScale T n A := by
  unfold isoB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, allBelow_iff] at h
  refine ⟨h.1, fun a ha a' ha' hA hA' => ?_⟩
  have h2 := h.2 a ha
  rw [Bool.or_eq_true, allBelow_iff] at h2
  rcases h2 with h2 | h2
  · simp [hA] at h2
  · have h3 := h2 a' ha'
    rw [Bool.or_eq_true] at h3
    rcases h3 with h3 | h3
    · simp [hA'] at h3
    · exact of_decide_eq_true h3

theorem perfectB_sound (T : Nat → Int) (n : Nat) (h : perfectB T n = true) : Perfect T n := by
  intro A hA hsize
  have h1 := (allBelow_iff _ _).mp h A hA
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · simp [hsize] at h1
  · exact isoB_sound T n A h1

theorem isoB_complete (T : Nat → Int) (n A : Nat) (h : IsometryUpToScale T n A) :
    isoB T n A = true := by
  unfold isoB
  rw [Bool.and_eq_true, decide_eq_true_eq, allBelow_iff]
  refine ⟨h.1, fun a ha => ?_⟩
  rw [Bool.or_eq_true, allBelow_iff]
  by_cases hA : a &&& A = a
  · right
    intro a' ha'
    rw [Bool.or_eq_true]
    by_cases hA' : a' &&& A = a'
    · exact Or.inr (decide_eq_true (h.2 a ha a' ha' hA hA'))
    · left; simp [hA']
  · left; simp [hA]

theorem perfectB_complete (T : Nat → Int) (n : Nat) (h : Perfect T n) : perfectB T n = true := by
  unfold perfectB
  rw [allBelow_iff]
  intro A hA
  rw [Bool.or_eq_true]
  by_cases hs : 2 * popc n A ≤ n
  · exact Or.inr (isoB_complete T n A (h A hA hs))
  · left; simp [hs]

/-- `perfectB` decides `Perfect` exactly (sound and complete). -/
theorem perfectB_iff (T : Nat → Int) (n : Nat) : perfectB T n = true ↔ Perfect T n :=
  ⟨perfectB_sound T n, perfectB_complete T n⟩

/-- `Perfect T n` is decidable, by the Boolean checker. -/
instance (T : Nat → Int) (n : Nat) : Decidable (Perfect T n) :=
  decidable_of_iff _ (perfectB_iff T n)

/-! ## The six-leg [[5,1,3]] tensor -/

/-- integer tensor read from two 64-bit masks: entry `+1` where `P` has a 1, `-1` where `N` has. -/
def ofMasks (P N : Nat) (c : Nat) : Int :=
  (if P.testBit c then 1 else 0) - (if N.testBit c then 1 else 0)

/-- The six-leg tensor of arXiv:1503.06237 eq. (A.5): `|ψ⟩ = |0̃⟩|0⟩ + |1̃⟩|1⟩`, legs 0-4 the five
    physical qubits of the [[5,1,3]] code, leg 5 the logical (bulk) leg. Entries ×4 (so ±1/0);
    generated by tools/happy_rt.py from the stabiliser state and checked below against the six
    stabiliser generators of eq. (A.5). -/
def T513 : Nat → Int := ofMasks 0x8460280000140621 0x1209419669829048

/-- One qubit: the matrix of `X^x Z^z` (no `Y`) has entry `(a, b)` nonzero only at
    `b = a + x`, where it is `(-1)^(z·a)`. -/
lemma toMatrix_pauliOfBits (xb zb : Bool) (h : ¬(xb = true ∧ zb = true)) (a b : Fin 2) :
    (pauliOfBits xb zb).toMatrix a b =
      if b = a + (if xb then 1 else 0) then (if zb = true ∧ a = 1 then -1 else 1) else 0 := by
  cases xb <;> cases zb <;> simp at h ⊢ <;> fin_cases a <;> fin_cases b <;>
    simp [pauliOfBits, PauliOperator.toMatrix, Xmat, Zmat]

/-- **Bridge 9.** QECLean's matrix of a mask-encoded Pauli operator with no `Y` factor acts on
    any vector `v` as a signed bit flip: `(P v)(a) = (∏ᵢ (-1)^(zᵢ aᵢ)) · v(a ⊕ x)`. -/
theorem mulVec_opOfMask (n m : ℕ) (hY : ∀ i : Fin n, ¬(m.testBit i = true ∧ m.testBit (n + i) = true))
    (v : NQubitBasis n → ℂ) (a : NQubitBasis n) :
    ((opOfMask n m).toMatrix *ᵥ v) a =
      (∏ i : Fin n, if m.testBit (n + i) = true ∧ a i = 1 then (-1 : ℂ) else 1) *
        v (fun i => a i + if m.testBit i then 1 else 0) := by
  have hrow : ∀ b : NQubitBasis n, (opOfMask n m).toMatrix a b =
      if b = (fun i => a i + if m.testBit i then 1 else 0) then
        ∏ i : Fin n, (if m.testBit (n + i) = true ∧ a i = 1 then (-1 : ℂ) else 1) else 0 := by
    intro b
    simp only [NQubitPauliOperator.toMatrix, opOfMask]
    simp_rw [toMatrix_pauliOfBits _ _ (hY _)]
    rw [Finset.prod_ite_zero]
    congr 1
    simp only [Finset.mem_univ, true_implies, funext_iff]
  simp only [mulVec, dotProduct, hrow, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- the basis state `a` of `n` qubits as a bitmask (bit `i` = qubit `i`) -/
def encB (n : ℕ) (a : NQubitBasis n) : ℕ :=
  RankCertificate.ofBitsFrom (fun i => if h : i < n then decide (a ⟨i, h⟩ = 1) else false) 0 n


/-- the six-leg tensor `T513` as a QECLean 6-qubit vector -/
def vecT513 : NQubitBasis 6 → ℂ := fun a => (T513 (encB 6 a) : ℂ)

/-- the fast integer check behind the bridge -/
theorem T513_fixed_int : ∀ g ∈ gens513, ∀ a : NQubitBasis 6,
    (∏ i : Fin 6, if (g.1 ||| g.2 <<< 6).testBit (6 + i) = true ∧ a i = 1 then (-1 : ℤ) else 1) *
      T513 (encB 6 (fun i => a i + if (g.1 ||| g.2 <<< 6).testBit i then 1 else 0)) =
    T513 (encB 6 a) := by
  decide +kernel

theorem gens513_noY : ∀ g ∈ gens513, ∀ i : Fin 6,
    ¬((g.1 ||| g.2 <<< 6).testBit i = true ∧ (g.1 ||| g.2 <<< 6).testBit (6 + i) = true) := by
  decide +kernel

/-- **`T513` is the stabilizer state of eq. (A.5), in QECLean's terms.** The vector is nonzero,
    and each of the six tile generators (`gens513`, which `tile_matches_fiveQubit` identifies
    with QECLean's `g1..g4`, `logicalX ⊗ X`, `logicalZ ⊗ Z`), as a QECLean Pauli group element,
    fixes it: `g.toMatrix *ᵥ vecT513 = vecT513`. -/
theorem T513_is_stabilizer_state :
    vecT513 ≠ 0 ∧
    ∀ g ∈ gens513, (elemOfMask 6 (g.1 ||| g.2 <<< 6)).toMatrix *ᵥ vecT513 = vecT513 := by
  refine ⟨fun h => ?_, fun g hg => ?_⟩
  · have h0 := congrFun h (fun _ => 0)
    simp only [vecT513, Pi.zero_apply, Int.cast_eq_zero] at h0
    revert h0; decide +kernel
  · funext a
    have hm : (elemOfMask 6 (g.1 ||| g.2 <<< 6)).toMatrix = (opOfMask 6 (g.1 ||| g.2 <<< 6)).toMatrix := by
      simp [elemOfMask, NQubitPauliGroupElement.toMatrix]
    rw [hm, mulVec_opOfMask 6 _ (gens513_noY g hg)]
    have key := congrArg (fun z : ℤ => (z : ℂ)) (T513_fixed_int g hg a)
    simp only [Int.cast_mul, Int.cast_prod, apply_ite (Int.cast (R := ℂ)), Int.cast_neg,
      Int.cast_one] at key
    simpa [vecT513] using key

/-- **Headline (Bar 2).** The six-leg [[5,1,3]] tensor is perfect. -/
theorem T513_perfect : Perfect T513 6 :=
  perfectB_sound T513 6 (by decide +kernel)

/-! ## Negative control: three Bell pairs is not perfect -/

/-- Three Bell pairs on legs (0,1), (2,3), (4,5). -/
def Bell3 : Nat → Int := ofMasks 0x9009000000009009 0

theorem Bell3_not_perfect : ¬ Perfect Bell3 6 := by
  intro h
  -- A = legs {0,1} (mask 3); configuration a = a' = 01 has zero norm, but gram 0 0 > 0.
  have h3 := (h 3 (by decide) (by decide +kernel)).2 1 (by decide) 1 (by decide)
    (by decide) (by decide)
  revert h3
  decide +kernel


/-! ## Gap 3c: complex tensors -/

/-- Gram matrix `(T†T)_{a a'} = Σ_b conj(T(a,b)) · T(a',b)` of a complex tensor, viewed as a map
    from the legs `A` to the complementary legs. -/
noncomputable def gramC (T : ℕ → ℂ) (n A a a' : ℕ) : ℂ :=
  ∑ x ∈ Finset.range (2 ^ n), if x &&& A = 0 then star (T (a ||| x)) * T (a' ||| x) else 0

/-- `T : A → Aᶜ` is proportional to an isometry: `T†T = c · 1` with `c > 0` real. -/
def IsometryUpToScaleC (T : ℕ → ℂ) (n A : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a < 2 ^ n, ∀ a' < 2 ^ n, a &&& A = a → a' &&& A = a' →
    gramC T n A a a' = if a = a' then (c : ℂ) else 0

/-- **Perfect tensor, complex entries** (HaPPY Definition 2). -/
def PerfectC (T : ℕ → ℂ) (n : ℕ) : Prop :=
  ∀ A < 2 ^ n, 2 * popc n A ≤ n → IsometryUpToScaleC T n A

lemma sumBelow_eq (n : ℕ) (f : ℕ → ℤ) : sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    show f k + sumBelow k f = sumBelow k f + f k
    exact add_comm _ _

lemma gramC_intCast (T : ℕ → ℤ) (n A a a' : ℕ) :
    gramC (fun c => (T c : ℂ)) n A a a' = ((gram T n A a a' : ℤ) : ℂ) := by
  rw [gram, sumBelow_eq, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The integer check transfers to the complex definition. -/
theorem perfectC_of_perfect (T : ℕ → ℤ) (n : ℕ) (h : Perfect T n) :
    PerfectC (fun c => (T c : ℂ)) n := by
  intro A hA hs
  obtain ⟨hpos, hiso⟩ := h A hA hs
  refine ⟨(gram T n A 0 0 : ℝ), by exact_mod_cast hpos, fun a ha a' ha' h1 h2 => ?_⟩
  rw [gramC_intCast, hiso a ha a' ha' h1 h2]
  split_ifs <;> simp

/-- Perfectness is invariant under any nonzero complex scale (so normalisation is irrelevant). -/
theorem perfectC_smul (T : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) (h : PerfectC T n) :
    PerfectC (fun c => z * T c) n := by
  intro A hA hs
  obtain ⟨c, hc, hiso⟩ := h A hA hs
  refine ⟨Complex.normSq z * c, mul_pos (Complex.normSq_pos.2 hz) hc,
    fun a ha a' ha' h1 h2 => ?_⟩
  have hg : gramC (fun c => z * T c) n A a a' = (Complex.normSq z : ℂ) * gramC T n A a a' := by
    simp only [gramC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [star_mul', Complex.star_def, Complex.normSq_eq_conj_mul_self]; ring
    · simp
  rw [hg, hiso a ha a' ha' h1 h2]
  split_ifs <;> push_cast <;> ring

/-- **Headline (gap 3c).** Every nonzero complex multiple of the six-leg [[5,1,3]] tensor — in
    particular the normalised state `T513 / ‖T513‖` — is a perfect tensor in the complex sense. -/
theorem T513_perfectC (z : ℂ) (hz : z ≠ 0) : PerfectC (fun c => z * (T513 c : ℂ)) 6 :=
  perfectC_smul _ 6 z hz (perfectC_of_perfect T513 6 T513_perfect)

/-! ## Bridge to QECLean's five-qubit code -/

open Quantum Quantum.StabilizerGroup.FiveQubit_5_1_3 in
/-- **Tile bridge.** The six generators of eq. (A.5) used in the contraction (`gens513`; X-mask in
    the low 6 bits, Z-mask in the next 6) are, on the five physical legs, QECLean's
    `FiveQubit_5_1_3` stabilizers `g1..g4` and logical operators `logicalX`, `logicalZ`; on the bulk
    leg 5 they act as `I, I, I, I, X, Z`. -/
theorem tile_matches_fiveQubit :
    gens513 = [(9, 6), (18, 12), (5, 24), (10, 17), (63, 0), (0, 63)] ∧
    (∀ i : Fin 5, opOfMask 6 (9 ||| 6 <<< 6) i.castSucc = g1.operators i) ∧
    (∀ i : Fin 5, opOfMask 6 (18 ||| 12 <<< 6) i.castSucc = g2.operators i) ∧
    (∀ i : Fin 5, opOfMask 6 (5 ||| 24 <<< 6) i.castSucc = g3.operators i) ∧
    (∀ i : Fin 5, opOfMask 6 (10 ||| 17 <<< 6) i.castSucc = g4.operators i) ∧
    (∀ i : Fin 5, opOfMask 6 (63 ||| 0 <<< 6) i.castSucc = logicalX.operators i) ∧
    (∀ i : Fin 5, opOfMask 6 (0 ||| 63 <<< 6) i.castSucc = logicalZ.operators i) ∧
    opOfMask 6 (9 ||| 6 <<< 6) (Fin.last 5) = PauliOperator.I ∧
    opOfMask 6 (18 ||| 12 <<< 6) (Fin.last 5) = PauliOperator.I ∧
    opOfMask 6 (5 ||| 24 <<< 6) (Fin.last 5) = PauliOperator.I ∧
    opOfMask 6 (10 ||| 17 <<< 6) (Fin.last 5) = PauliOperator.I ∧
    opOfMask 6 (63 ||| 0 <<< 6) (Fin.last 5) = PauliOperator.X ∧
    opOfMask 6 (0 ||| 63 <<< 6) (Fin.last 5) = PauliOperator.Z := by
  decide +kernel

open Quantum.StabilizerGroup in
/-- The tile's physical code has distance 3 — QECLean's theorem, cited (not re-proved). -/
theorem tile_code_distance :
    HasCodeDistance FiveQubit_5_1_3.stabilizerCode 3 :=
  FiveQubit_5_1_3.code_has_distance_three

end HappyQEC.Tile
