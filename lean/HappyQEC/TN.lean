/-
  HappyQEC/TN.lean — a minimal tensor-network layer and the stabilizer-contraction rule (gap N).

  Tensors on a finite set of legs `ι` are functions `(ι → Fin 2) → ℤ` (one bit per leg; the bit
  convention is QECLean's `QubitBasis = Fin 2`). Generic in the legs, the boundary and the edges:

  * `W x z f` — the Pauli `Z^z X^x` (up to the phase that turns `ZX` into `Y`) acting on `f`:
    `(W x z f) a = (-1)^(z·a) · f (a + x)`. `W_W` is the product rule
    `W x₁ z₁ ∘ W x₂ z₂ = (-1)^(z₂·x₁) · W (x₁+x₂) (z₁+z₂)`.
  * `prodTensor` — the tensor product of one tensor per tile; `W_emb_prodTensor`: a Pauli that
    fixes one tile tensor, placed on that tile, fixes the product tensor.
  * `foldRows`, `fixes_foldRows` — multiplying a list of fixing Paulis gives a signed Pauli
    `s · W X Z` that still fixes the tensor; the sign `s` is tracked exactly.
  * `contract role f` — contraction of a network: every leg `l` is either a boundary leg
    (`role l = inl b`) or an end of an internal edge (`role l = inr k`); all legs of one edge
    are summed together over one shared bit (the Bell-pair / delta contraction, unnormalised).
  * `contract_W` (**the contraction rule**): if the X-part of `W x z` is constant on every edge
    and its Z-part has even weight on every edge, then contracting `W x z f` equals applying the
    boundary restriction `W xb zb` to the contracted tensor. `contract_fixed`: a signed Pauli
    fixing `f` restricts to a signed Pauli (same sign) fixing `contract role f`.
-/
import Mathlib

namespace HappyQEC.TN

open Finset

/-- the sign character of `Fin 2`: `0 ↦ 1`, `1 ↦ -1` -/
def chi (s : Fin 2) : ℤ := if s = 0 then 1 else -1

lemma chi_add (s t : Fin 2) : chi (s + t) = chi s * chi t := by
  fin_cases s <;> fin_cases t <;> decide

lemma chi_mul_self (s : Fin 2) : chi s * chi s = 1 := by fin_cases s <;> decide

section Legs

variable {ι : Type*} [Fintype ι]

/-- the 𝔽₂ dot product of two bit vectors -/
def dot (z a : ι → Fin 2) : Fin 2 := ∑ i, z i * a i

lemma dot_add_right (z a b : ι → Fin 2) : dot z (a + b) = dot z a + dot z b := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (z₁ z₂ a : ι → Fin 2) : dot (z₁ + z₂) a = dot z₁ a + dot z₂ a := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- `Z^z X^x` on a tensor: `(W x z f) a = (-1)^(z·a) · f (a + x)` -/
def W (x z : ι → Fin 2) (f : (ι → Fin 2) → ℤ) : (ι → Fin 2) → ℤ :=
  fun a => chi (dot z a) * f (a + x)

/-- **Product rule.** `W x₁ z₁ (W x₂ z₂ f) = (-1)^(z₂·x₁) · W (x₁+x₂) (z₁+z₂) f`. -/
theorem W_W (x₁ z₁ x₂ z₂ : ι → Fin 2) (f : (ι → Fin 2) → ℤ) (a : ι → Fin 2) :
    W x₁ z₁ (W x₂ z₂ f) a = chi (dot z₂ x₁) * W (x₁ + x₂) (z₁ + z₂) f a := by
  simp only [W, dot_add_right, dot_add_left, chi_add, add_assoc]
  ring

/-- `f` is fixed by the signed Pauli `s · W x z` -/
def Fixes (s : ℤ) (x z : ι → Fin 2) (f : (ι → Fin 2) → ℤ) : Prop :=
  ∀ a, s * W x z f a = f a

/-- one multiplication step: sign, X-part, Z-part -/
def step (st : ℤ × (ι → Fin 2) × (ι → Fin 2)) (r : (ι → Fin 2) × (ι → Fin 2)) :
    ℤ × (ι → Fin 2) × (ι → Fin 2) :=
  (st.1 * chi (dot r.2 st.2.1), st.2.1 + r.1, st.2.2 + r.2)

/-- the signed product of a list of Paulis `W r.1 r.2`, in list order -/
def foldRows (rows : List ((ι → Fin 2) × (ι → Fin 2))) : ℤ × (ι → Fin 2) × (ι → Fin 2) :=
  rows.foldl step (1, 0, 0)

lemma fixes_step (f : (ι → Fin 2) → ℤ) (st : ℤ × (ι → Fin 2) × (ι → Fin 2))
    (r : (ι → Fin 2) × (ι → Fin 2)) (hst : Fixes st.1 st.2.1 st.2.2 f)
    (hr : W r.1 r.2 f = f) : Fixes (step st r).1 (step st r).2.1 (step st r).2.2 f := by
  intro a
  have h := W_W st.2.1 st.2.2 r.1 r.2 f a
  rw [hr] at h
  simp only [step]
  rw [mul_assoc, ← h]
  exact hst a

lemma fixes_foldl (f : (ι → Fin 2) → ℤ) :
    ∀ (rows : List ((ι → Fin 2) × (ι → Fin 2))) (st : ℤ × (ι → Fin 2) × (ι → Fin 2)),
      Fixes st.1 st.2.1 st.2.2 f → (∀ r ∈ rows, W r.1 r.2 f = f) →
      Fixes (rows.foldl step st).1 (rows.foldl step st).2.1 (rows.foldl step st).2.2 f
  | [], _, hst, _ => hst
  | r :: rs, st, hst, hr => by
    simp only [List.foldl_cons]
    exact fixes_foldl f rs (step st r)
      (fixes_step f st r hst (hr r (List.mem_cons_self ..)))
      (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))

/-- **Products of fixing Paulis fix, with the sign tracked.** -/
theorem fixes_foldRows (f : (ι → Fin 2) → ℤ) (rows : List ((ι → Fin 2) × (ι → Fin 2)))
    (hr : ∀ r ∈ rows, W r.1 r.2 f = f) :
    Fixes (foldRows rows).1 (foldRows rows).2.1 (foldRows rows).2.2 f :=
  fixes_foldl f rows (1, 0, 0) (fun a => by simp [W, dot, chi]) hr

end Legs

/-! ## Tensor products of tiles -/

section Product

variable {T K : Type*} [Fintype T] [DecidableEq T] [Fintype K]

/-- the tensor product of one tensor `g t` per tile `t`, legs `T × K` -/
def prodTensor (g : T → (K → Fin 2) → ℤ) : (T × K → Fin 2) → ℤ :=
  fun a => ∏ t, g t (fun l => a (t, l))

/-- a bit vector on tile `t`'s legs, placed in the network (zero on the other tiles) -/
def emb (t : T) (v : K → Fin 2) : T × K → Fin 2 := fun p => if p.1 = t then v p.2 else 0

lemma dot_emb (t : T) (z : K → Fin 2) (a : T × K → Fin 2) :
    dot (emb t z) a = dot z (fun l => a (t, l)) := by
  simp only [dot, emb, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **A tile stabilizer fixes the product tensor.** -/
theorem W_emb_prodTensor (g : T → (K → Fin 2) → ℤ) (t : T) (x z : K → Fin 2)
    (h : W x z (g t) = g t) : W (emb t x) (emb t z) (prodTensor g) = prodTensor g := by
  funext a
  have ht := congrFun h (fun l => a (t, l))
  simp only [W] at ht
  simp only [W, prodTensor, dot_emb]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase _ (fun t' => g t' (fun l => a (t', l))) (Finset.mem_univ t)]
  have hrest : ∏ t' ∈ Finset.univ.erase t, g t' (fun l => (a + emb t x) (t', l)) =
      ∏ t' ∈ Finset.univ.erase t, g t' (fun l => a (t', l)) := by
    refine Finset.prod_congr rfl (fun t' ht' => ?_)
    have hne : t' ≠ t := Finset.ne_of_mem_erase ht'
    congr 1
    funext l
    simp [emb, hne]
  rw [hrest, ← mul_assoc]
  congr 1
  rw [← ht]
  congr 2
  funext l
  simp [emb]

end Product

/-! ## Contraction -/

section Contract

set_option linter.unusedSectionVars false

variable {ι B E : Type*} [Fintype ι] [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

/-- the leg configuration with boundary bits `y` and edge bits `w` -/
def assemble (role : ι → B ⊕ E) (y : B → Fin 2) (w : E → Fin 2) : ι → Fin 2 :=
  fun l => Sum.elim y w (role l)

/-- **Contraction of a tensor network**: sum over one shared bit per internal edge. -/
def contract (role : ι → B ⊕ E) (f : (ι → Fin 2) → ℤ) : (B → Fin 2) → ℤ :=
  fun y => ∑ w : E → Fin 2, f (assemble role y w)

/-- the Z-weight (mod 2) of `z` on the legs with role `r` -/
def fiberSum (role : ι → B ⊕ E) (z : ι → Fin 2) (r : B ⊕ E) : Fin 2 :=
  ∑ l ∈ Finset.univ.filter (fun l => role l = r), z l

lemma assemble_add (role : ι → B ⊕ E) (y xb : B → Fin 2) (w xe : E → Fin 2) :
    assemble role y w + assemble role xb xe = assemble role (y + xb) (w + xe) := by
  funext l
  simp only [assemble, Pi.add_apply]
  cases role l <;> rfl

lemma dot_assemble (role : ι → B ⊕ E) (z : ι → Fin 2)
    (hz : ∀ k, fiberSum role z (Sum.inr k) = 0) (y : B → Fin 2) (w : E → Fin 2) :
    dot z (assemble role y w) = dot (fun b => fiberSum role z (Sum.inl b)) y := by
  unfold dot assemble
  rw [← Finset.sum_fiberwise Finset.univ role (fun l => z l * Sum.elim y w (role l))]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ r : B ⊕ E, ∑ l ∈ Finset.univ.filter (fun l => role l = r),
      z l * Sum.elim y w (role l) = fiberSum role z r * Sum.elim y w r := by
    intro r
    rw [fiberSum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [(Finset.mem_filter.mp hl).2]
  simp only [h1, hz, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl]

/-- **The stabilizer-contraction rule.** If the X-part of `W x z` is the same on all legs of
    each edge (`x = assemble role xb xe`) and its Z-part has even weight on each edge, then
    contracting `W x z f` is the same as applying the boundary Pauli `W xb zb` to the
    contracted tensor, where `zb b` is the Z-bit on boundary leg(s) `b`. -/
theorem contract_W (role : ι → B ⊕ E) (xb : B → Fin 2) (xe : E → Fin 2)
    (z : ι → Fin 2) (hz : ∀ k, fiberSum role z (Sum.inr k) = 0) (f : (ι → Fin 2) → ℤ) :
    contract role (W (assemble role xb xe) z f) =
      W xb (fun b => fiberSum role z (Sum.inl b)) (contract role f) := by
  funext y
  simp only [contract, W, dot_assemble role z hz, assemble_add, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight xe) _ _ (fun w => rfl)

/-- **Contraction keeps a signed stabilizer, with the same sign.** -/
theorem contract_fixed (role : ι → B ⊕ E) (s : ℤ) (xb : B → Fin 2)
    (xe : E → Fin 2) (z : ι → Fin 2) (hz : ∀ k, fiberSum role z (Sum.inr k) = 0)
    (f : (ι → Fin 2) → ℤ) (hf : Fixes s (assemble role xb xe) z f) :
    Fixes s xb (fun b => fiberSum role z (Sum.inl b)) (contract role f) := by
  intro y
  rw [← contract_W role xb xe z hz f]
  simp only [contract, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun w _ => hf _)

end Contract

end HappyQEC.TN
