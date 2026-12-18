/-
  HappyQEC/S4/Arc.lean — HaPPY RT for every radius, stage S4.

  Arithmetic facts about the frozen `contiguous n s len` (Statement.lean):
  * membership as a linear condition (`mem_contiguous_iff`);
  * the complement of an arc is an arc (`compl_contiguous`);
  * the preimage of an arc under a strictly increasing map `[0, m) → [0, n)` is empty, everything,
    or an arc of `[0, m)` (`preimage_arc`).
-/
import HappyQEC.Tiling.Statement

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

/-- `p` lies on the arc of `len` positions starting at `s`, cyclically mod `n`. -/
def InArc (n s len p : ℕ) : Prop := (s ≤ p ∧ p < s + len) ∨ (p + n < s + len)

instance (n s len p : ℕ) : Decidable (InArc n s len p) := by unfold InArc; infer_instance

theorem mod_rel (n s p : ℕ) (hs : s < n) (hp : p < n) :
    (p + n - s) % n = if s ≤ p then p - s else p + n - s := by
  split_ifs with h
  · rw [show p + n - s = (p - s) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem mem_contiguous_iff (n s len : ℕ) (hs : s < n) (b : Fin n) :
    b ∈ contiguous n s len ↔ InArc n s len b := by
  unfold contiguous InArc
  rw [Finset.mem_filter, mod_rel n s b hs b.2]
  simp only [Finset.mem_univ, true_and]
  have := b.2
  split_ifs <;> omega

theorem compl_contiguous (n s len : ℕ) (hs : s < n) (hl : len < n) :
    (contiguous n s len)ᶜ = contiguous n ((s + len) % n) (n - len) := by
  ext b
  rw [Finset.mem_compl, mem_contiguous_iff n s len hs,
    mem_contiguous_iff n _ _ (Nat.mod_lt _ (by omega))]
  have hb := b.2
  unfold InArc
  rcases Nat.lt_or_ge (s + len) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show (s + len) % n = s + len - n by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]]
    omega

/-- A down-closed predicate on `[0, m)` is an initial segment, of length its count. -/
theorem downClosed_initial (Q : ℕ → Prop) [DecidablePred Q] (m : ℕ)
    (hQ : ∀ x y, x ≤ y → y < m → Q y → Q x) :
    ∀ x < m, Q x ↔ x < ((Finset.range m).filter Q).card := by
  induction m with
  | zero => intro x hx; omega
  | succ m ih =>
    have ih' := ih (fun x y hxy hy => hQ x y hxy (by omega))
    have hle : ((Finset.range m).filter Q).card ≤ m := by
      have := Finset.card_filter_le (Finset.range m) Q
      simpa using this
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hm : Q m
    · rw [if_pos hm, Finset.card_insert_of_notMem (by simp)]
      have hall : ((Finset.range m).filter Q).card = m := by
        have : (Finset.range m).filter Q = Finset.range m := by
          apply Finset.filter_true_of_mem
          intro x hx
          exact hQ x m (by simp at hx; omega) (by omega) hm
        rw [this, Finset.card_range]
      intro x hx
      rw [hall]
      exact ⟨fun _ => hx, fun _ => hQ x m (by omega) (by omega) hm⟩
    · rw [if_neg hm]
      intro x hx
      rcases Nat.lt_or_ge x m with h | h
      · exact ih' x h
      · have : x = m := by omega
        subst this
        exact ⟨fun h => absurd h hm, fun h => by omega⟩

/-- **Preimage of an arc.** For `g` strictly increasing on `[0, m)` into `[0, n)`, the set of
    `b < m` with `g b` on the arc `(s, len)` is empty, everything, or an arc of `[0, m)`. -/
theorem preimage_arc (m n s len : ℕ) (hs : s < n) (hl : len < n) (g : ℕ → ℕ)
    (hg : ∀ b b', b < b' → b' < m → g b < g b') (hgn : ∀ b < m, g b < n) :
    (∀ b < m, ¬ InArc n s len (g b)) ∨ (∀ b < m, InArc n s len (g b)) ∨
    ∃ s' len', s' < m ∧ 0 < len' ∧ len' < m ∧ ∀ b < m, (InArc n s len (g b) ↔ InArc m s' len' b) := by
  classical
  -- b0 = number of b with g b < s; these are exactly the b < b0
  set b0 := ((Finset.range m).filter fun b => g b < s).card with hb0
  have hb0' : ∀ b < m, g b < s ↔ b < b0 :=
    downClosed_initial (fun b => g b < s) m (fun x y hxy hy h => by
      rcases Nat.eq_or_lt_of_le hxy with rfl | hxy
      · exact h
      · exact lt_trans (hg x y hxy hy) h)
  have hb0m : b0 ≤ m := by
    have := Finset.card_filter_le (Finset.range m) (fun b => g b < s)
    simp only [Finset.card_range] at this; omega
  -- cyclic rank from b0, its inverse, relative position on the big circle
  let σ : ℕ → ℕ := fun b => if b0 ≤ b then b - b0 else b + m - b0
  let τ : ℕ → ℕ := fun x => if x + b0 < m then x + b0 else x + b0 - m
  let ρ : ℕ → ℕ := fun b => if s ≤ g b then g b - s else g b + n - s
  have hρ : ∀ b < m, (InArc n s len (g b) ↔ ρ b < len) := by
    intro b hb
    have := hgn b hb
    simp only [ρ, InArc]
    split_ifs <;> omega
  have hτm : ∀ x < m, τ x < m := by intro x hx; simp only [τ]; split_ifs <;> omega
  have hστ : ∀ x < m, σ (τ x) = x := by
    intro x hx; simp only [σ, τ]; split_ifs <;> omega
  have hτσ : ∀ b < m, τ (σ b) = b := by
    intro b hb; simp only [σ, τ]; split_ifs <;> omega
  have hσm : ∀ b < m, σ b < m := by
    intro b hb; simp only [σ]; split_ifs <;> omega
  -- ρ is strictly increasing in σ
  have hmono : ∀ b b', b < m → b' < m → σ b < σ b' → ρ b < ρ b' := by
    intro b b' hb hb' hlt
    have e1 := hb0' b hb
    have e2 := hb0' b' hb'
    have g1 := hgn b hb
    have g2 := hgn b' hb'
    rcases Nat.lt_trichotomy b b' with h | rfl | h
    · have := hg b b' h hb'
      simp only [σ, ρ] at hlt ⊢
      split_ifs at hlt ⊢ <;> omega
    · omega
    · have := hg b' b h hb
      simp only [σ, ρ] at hlt ⊢
      split_ifs at hlt ⊢ <;> omega
  -- Q x := the element of rank x lies on the arc; down-closed
  let Q : ℕ → Prop := fun x => ρ (τ x) < len
  have hQ : ∀ x y, x ≤ y → y < m → Q y → Q x := by
    intro x y hxy hy h
    rcases Nat.eq_or_lt_of_le hxy with rfl | hxy
    · exact h
    · have := hmono (τ x) (τ y) (hτm x (by omega)) (hτm y hy)
        (by rw [hστ x (by omega), hστ y hy]; exact hxy)
      exact lt_trans this h
  set L := ((Finset.range m).filter Q).card with hL
  have hLm : L ≤ m := by
    have := Finset.card_filter_le (Finset.range m) Q
    simp only [Finset.card_range] at this; omega
  have hQL := downClosed_initial Q m hQ
  have key : ∀ b < m, (InArc n s len (g b) ↔ σ b < L) := by
    intro b hb
    rw [hρ b hb, ← hQL (σ b) (hσm b hb)]
    simp only [Q, hτσ b hb]
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · left; intro b hb h; have := (key b hb).mp h; omega
  rcases Nat.eq_or_lt_of_le hLm with hm | hlt
  · right; left; intro b hb; exact (key b hb).mpr (by have := hσm b hb; omega)
  · right; right
    refine ⟨b0 % m, L, Nat.mod_lt _ (by omega), hpos, hlt, ?_⟩
    intro b hb
    rw [key b hb]
    simp only [σ, InArc]
    rcases Nat.eq_or_lt_of_le hb0m with he | hlt'
    · rw [he, Nat.mod_self]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt hlt']; split_ifs <;> omega

end S4
end HappyQEC.Tiling
