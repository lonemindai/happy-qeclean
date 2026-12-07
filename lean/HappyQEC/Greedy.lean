/-
  HappyQEC/Greedy.lean — the HaPPY greedy algorithm on a generic finite tensor network
 .

  A network has tiles `0 … nT-1`, a list of internal edges (each joins one leg of tile `a`
  to one leg of tile `b`) and a list of boundary legs `(label, tile)`. A boundary region `A`
  is a bitmask over the labels; a set of absorbed tiles `W` is a bitmask over the tiles.

  Greedy algorithm (Pastawski–Yoshida–Harlow–Preskill 2015, §5): start with no tile absorbed;
  a leg of tile `t` is *held* if it is a boundary leg in `A`, or an internal leg whose other
  end is an absorbed tile; absorb any tile with at least half of its legs held; stop when no
  tile qualifies. The output cut is the set of legs with their two ends on different sides of
  (A ∪ absorbed tiles) | (the rest).

  Proved here, for every network and every region:
  * `step_wf`            — no infinite sequence of absorptions exists, in any order (termination);
  * `greedy_reach`, `greedy_stuck` — the computable `greedy` is reached by legal absorptions
                           and no tile is absorbable at its output;
  * `stuck_unique`, `greedy_eq_of_run` — every order of absorption that stops ends at the same
                           tile set, namely `greedy` (order independence);
  * `greedy_least`       — `greedy` is the least tile set closed under absorption;
  * `cut_separates`      — the output cut is a valid cut: every walk through the network from a
                           region leg to a complement leg crosses a cut leg;
  * `cutSize_step`, `greedy_cut_le` — each absorption changes the cut by `deg − 2·held ≤ 0`, so
                           the greedy cut is never longer than the region itself (no self-loops).
-/
import Mathlib.Logic.Relation

namespace HappyQEC.Greedy

/-- A finite tensor network: tiles `0 … nT-1`; `internal` = internal edges `(a, b)`, each the
    contraction of one leg of tile `a` with one leg of tile `b`; `bdy` = boundary legs
    `(label, tile)`, the label being the leg's position in a region bitmask. -/
structure Net where
  nT : Nat
  internal : List (Nat × Nat)
  bdy : List (Nat × Nat)

namespace Net
variable (N : Net)

/-- number of legs of tile `t` (an internal edge with both ends at `t` counts twice) -/
def deg (t : Nat) : Nat :=
  N.internal.countP (fun e => e.1 == t) + N.internal.countP (fun e => e.2 == t) +
    N.bdy.countP (fun b => b.2 == t)

/-- number of *held* legs of tile `t` when the region is `A` and the absorbed tiles are `W`:
    boundary legs of `t` in `A`, plus internal legs of `t` whose other end is in `W` -/
def held (A W t : Nat) : Nat :=
  N.internal.countP (fun e => e.1 == t && W.testBit e.2) +
    N.internal.countP (fun e => e.2 == t && W.testBit e.1) +
    N.bdy.countP (fun b => b.2 == t && A.testBit b.1)

/-- tile `t` may be absorbed: it is a tile, not yet absorbed, and at least half its legs are held -/
def absorbable (A W t : Nat) : Bool :=
  decide (t < N.nT) && !W.testBit t && decide (N.deg t ≤ 2 * N.held A W t)

/-- one greedy move: absorb some absorbable tile `t` -/
def Step (A W W' : Nat) : Prop := ∃ t, N.absorbable A W t = true ∧ W' = W ||| 2 ^ t

/-- the algorithm stops at `W`: no tile is absorbable -/
def Stuck (A W : Nat) : Prop := ∀ t, N.absorbable A W t = false

/-- `C` is closed under absorption: every tile with at least half its legs held is in `C` -/
def Closed (A C : Nat) : Prop := ∀ t, t < N.nT → N.deg t ≤ 2 * N.held A C t → C.testBit t = true

/-- a deterministic choice: absorb the lowest-numbered absorbable tile -/
def next (A W : Nat) : Option Nat :=
  ((List.range N.nT).find? (N.absorbable A W)).map (fun t => W ||| 2 ^ t)

/-- run at most `k` greedy moves -/
def run (A : Nat) : Nat → Nat → Nat
  | 0, W => W
  | k + 1, W => match N.next A W with
    | none => W
    | some W' => run A k W'

/-- **the greedy algorithm**: absorbed tile set for region `A`, starting from no tile -/
def greedy (A : Nat) : Nat := N.run A (N.nT + 1) 0

/-! ## The cut -/

/-- internal edge `e` is cut by `W` -/
def cutI (W : Nat) (e : Nat × Nat) : Bool := W.testBit e.1 != W.testBit e.2

/-- boundary leg `b` is cut: its tile is on the other side from its region membership -/
def cutB (A W : Nat) (b : Nat × Nat) : Bool := W.testBit b.2 != A.testBit b.1

/-- number of legs cut by the bipartition (A ∪ W) | (rest) -/
def cutSize (A W : Nat) : Nat :=
  N.internal.countP (cutI W) + N.bdy.countP (cutB A W)

/-- number of boundary legs in the region (the trivial cut) -/
def regionSize (A : Nat) : Nat := N.bdy.countP (fun b => A.testBit b.1)

/-- number of absorbed tiles (below `nT`) -/
def cnt (W : Nat) : Nat := (List.range N.nT).countP (fun t => W.testBit t)

/-- `es` is a walk along internal edges from tile `u` to tile `v` -/
def IsWalk : List (Nat × Nat) → Nat → Nat → Prop
  | [], u, v => u = v
  | e :: es, u, v => e ∈ N.internal ∧
      ((e.1 = u ∧ IsWalk es e.2 v) ∨ (e.2 = u ∧ IsWalk es e.1 v))

end Net

/-! ## Bit lemmas -/

theorem testBit_insert (W t i : Nat) : (W ||| 2 ^ t).testBit i = (W.testBit i || decide (t = i)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem subset_insert (W t : Nat) : ∀ i, W.testBit i = true → (W ||| 2 ^ t).testBit i = true := by
  intro i h; rw [testBit_insert, h]; rfl

/-! ## Counting lemmas -/

theorem countP_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := List.countP_mono_left h

theorem countP_lt {α : Type} : ∀ (l : List α) (p q : α → Bool),
    (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
    l.countP p < l.countP q
  | [], _, _, _, ⟨x, hx, _⟩ => absurd hx (List.not_mem_nil)
  | a :: l, p, q, h, ⟨x, hx, hqx, hpx⟩ => by
    rw [List.countP_cons, List.countP_cons]
    have hl : ∀ y ∈ l, p y = true → q y = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have := countP_mono l p q hl
      simp [hqx, hpx]; omega
    · have h1 := countP_lt l p q hl ⟨x, hx', hqx, hpx⟩
      have h2 : (if p a = true then 1 else 0) ≤ (if q a = true then 1 else 0) := by
        by_cases hp : p a = true
        · simp [hp, h a (List.mem_cons_self ..) hp]
        · simp [hp]
      omega

/-- a linear identity between counts follows from the same identity element by element -/
theorem countP_lin {α : Type} : ∀ (l : List α) (p q r u v w : α → Bool),
    (∀ x ∈ l, (p x).toNat + 2 * (q x).toNat + 2 * (r x).toNat =
      (u x).toNat + (v x).toNat + (w x).toNat) →
    l.countP p + 2 * l.countP q + 2 * l.countP r = l.countP u + l.countP v + l.countP w
  | [], _, _, _, _, _, _, _ => by simp
  | a :: l, p, q, r, u, v, w, h => by
    have ih := countP_lin l p q r u v w (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    have e : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by intro b; cases b <;> rfl
    simp only [List.countP_cons, e]
    omega

/-- the two-predicate case of `countP_lin` -/
theorem countP_lin2 {α : Type} (l : List α) (p q u v : α → Bool)
    (h : ∀ x ∈ l, (p x).toNat + 2 * (q x).toNat = (u x).toNat + (v x).toNat) :
    l.countP p + 2 * l.countP q = l.countP u + l.countP v := by
  have := countP_lin l p q (fun _ => false) u v (fun _ => false)
    (fun x hx => by simpa using h x hx)
  simpa using this

namespace Net
variable (N : Net)

/-! ## Monotonicity: holding more tiles never un-holds a leg -/

theorem held_mono (A W W' t : Nat) (h : ∀ i, W.testBit i = true → W'.testBit i = true) :
    N.held A W t ≤ N.held A W' t := by
  unfold held
  have h1 := countP_mono N.internal (fun e => e.1 == t && W.testBit e.2)
    (fun e => e.1 == t && W'.testBit e.2) (fun e _ he => by
      simp only [Bool.and_eq_true] at he ⊢; exact ⟨he.1, h _ he.2⟩)
  have h2 := countP_mono N.internal (fun e => e.2 == t && W.testBit e.1)
    (fun e => e.2 == t && W'.testBit e.1) (fun e _ he => by
      simp only [Bool.and_eq_true] at he ⊢; exact ⟨he.1, h _ he.2⟩)
  omega

theorem absorbable_spec (A W t : Nat) :
    N.absorbable A W t = true ↔ t < N.nT ∧ W.testBit t = false ∧ N.deg t ≤ 2 * N.held A W t := by
  simp [absorbable, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## Termination -/

theorem cnt_le (W : Nat) : N.cnt W ≤ N.nT := by
  unfold cnt; exact Nat.le_trans List.countP_le_length (by simp)

theorem cnt_step {A W W' : Nat} (h : N.Step A W W') : N.cnt W < N.cnt W' := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [absorbable_spec] at ht
  unfold cnt
  apply countP_lt
  · intro i _ hi; exact subset_insert W t i hi
  · exact ⟨t, List.mem_range.mpr ht.1, by rw [testBit_insert]; simp, ht.2.1⟩

/-- **Termination, any order.** There is no infinite sequence of greedy moves: the relation
    "`W'` is obtained from `W` by absorbing one tile" is well-founded (read backwards). -/
theorem step_wf (A : Nat) : WellFounded (fun W' W => N.Step A W W') := by
  refine Subrelation.wf (r := (measure fun W => N.nT - N.cnt W).1) ?_ (measure _).wf
  intro W' W h
  show N.nT - N.cnt W' < N.nT - N.cnt W
  have h1 := N.cnt_step h
  have h2 := N.cnt_le W'
  omega

/-- every chain of moves has at most `nT` steps -/
theorem steps_le (A : Nat) : ∀ {W W' : Nat},
    Relation.ReflTransGen (N.Step A) W W' → N.cnt W ≤ N.cnt W' := by
  intro W W' h
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (N.cnt_step hs))

/-! ## The deterministic run -/

theorem next_none {A W : Nat} (h : N.next A W = none) : N.Stuck A W := by
  intro t
  unfold next at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  by_cases ht : t < N.nT
  · simpa using h t (List.mem_range.mpr ht)
  · simp [absorbable, ht]

theorem next_some {A W W' : Nat} (h : N.next A W = some W') : N.Step A W W' := by
  unfold next at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, List.find?_some ht, rfl⟩

theorem run_reach (A : Nat) : ∀ k W, Relation.ReflTransGen (N.Step A) W (N.run A k W)
  | 0, W => Relation.ReflTransGen.refl
  | k + 1, W => by
    unfold run
    cases hn : N.next A W with
    | none => exact Relation.ReflTransGen.refl
    | some W' => exact Relation.ReflTransGen.head (N.next_some hn) (run_reach A k W')

theorem run_stuck_or (A : Nat) : ∀ k W, N.Stuck A (N.run A k W) ∨ N.cnt W + k ≤ N.cnt (N.run A k W)
  | 0, W => Or.inr (by simp [run])
  | k + 1, W => by
    unfold run
    cases hn : N.next A W with
    | none => exact Or.inl (N.next_none hn)
    | some W' =>
      rcases run_stuck_or A k W' with h | h
      · exact Or.inl h
      · right; have := N.cnt_step (N.next_some hn); simp only; omega

/-- the greedy output is reached from the empty set by legal moves -/
theorem greedy_reach (A : Nat) : Relation.ReflTransGen (N.Step A) 0 (N.greedy A) :=
  N.run_reach A _ 0

/-- **Termination of the computable algorithm.** At the greedy output no tile is absorbable. -/
theorem greedy_stuck (A : Nat) : N.Stuck A (N.greedy A) := by
  rcases N.run_stuck_or A (N.nT + 1) 0 with h | h
  · exact h
  · have := N.cnt_le (N.run A (N.nT + 1) 0); unfold greedy; omega

/-! ## Order independence -/

/-- tile sets reachable from the empty set contain only tiles `< nT` -/
theorem reach_bounded (A : Nat) {W : Nat} (h : Relation.ReflTransGen (N.Step A) 0 W) :
    ∀ i, W.testBit i = true → i < N.nT := by
  induction h with
  | refl => intro i hi; simp at hi
  | tail _ hs ih =>
    obtain ⟨t, ht, rfl⟩ := hs
    rw [absorbable_spec] at ht
    intro i hi
    rw [testBit_insert, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact ih i hi
    · exact ht.1

/-- every set reachable from the empty set lies inside every closed set -/
theorem reach_sub_closed (A C : Nat) (hC : N.Closed A C) {W : Nat}
    (h : Relation.ReflTransGen (N.Step A) 0 W) : ∀ i, W.testBit i = true → C.testBit i = true := by
  induction h with
  | refl => intro i hi; simp at hi
  | tail _ hs ih =>
    obtain ⟨t, ht, rfl⟩ := hs
    rw [absorbable_spec] at ht
    intro i hi
    rw [testBit_insert, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact ih i hi
    · exact hC _ ht.1 (Nat.le_trans ht.2.2 (Nat.mul_le_mul_left 2 (N.held_mono A _ C _ ih)))

/-- a set at which the algorithm stops is closed under absorption -/
theorem stuck_closed (A W : Nat) (hs : N.Stuck A W) :
    N.Closed A W := by
  intro t ht hd
  cases hb : W.testBit t
  · have := hs t
    simp [absorbable, ht, hd, hb] at this
  · rfl

/-- **Order independence.** Any two runs of the greedy algorithm (any order of absorptions)
    that stop, end at the same tile set. -/
theorem stuck_unique (A W₁ W₂ : Nat)
    (h₁ : Relation.ReflTransGen (N.Step A) 0 W₁) (s₁ : N.Stuck A W₁)
    (h₂ : Relation.ReflTransGen (N.Step A) 0 W₂) (s₂ : N.Stuck A W₂) : W₁ = W₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a := N.reach_sub_closed A W₂ (N.stuck_closed A W₂ s₂) h₁ i
  have b := N.reach_sub_closed A W₁ (N.stuck_closed A W₁ s₁) h₂ i
  cases h1 : W₁.testBit i <;> cases h2 : W₂.testBit i <;> simp_all

/-- every stopping run, in any order, ends at `greedy A` -/
theorem greedy_eq_of_run (A W : Nat) (h : Relation.ReflTransGen (N.Step A) 0 W)
    (s : N.Stuck A W) : W = N.greedy A :=
  N.stuck_unique A W _ h s (N.greedy_reach A) (N.greedy_stuck A)

/-- `greedy A` is the least tile set closed under absorption -/
theorem greedy_least (A C : Nat) (hC : N.Closed A C) :
    ∀ i, (N.greedy A).testBit i = true → C.testBit i = true :=
  N.reach_sub_closed A C hC (N.greedy_reach A)

theorem greedy_closed (A : Nat) : N.Closed A (N.greedy A) :=
  N.stuck_closed A _ (N.greedy_stuck A)

/-! ## The output is a valid cut -/

/-- a walk from an absorbed tile to a non-absorbed tile uses a cut internal edge -/
theorem walk_cut (W : Nat) : ∀ (es : List (Nat × Nat)) (u v : Nat), N.IsWalk es u v →
    W.testBit u = true → W.testBit v = false → ∃ e ∈ es, cutI W e = true
  | [], u, v, h, hu, hv => by
    simp only [IsWalk] at h; subst h; rw [hu] at hv; exact absurd hv (by simp)
  | e :: es, u, v, h, hu, hv => by
    obtain ⟨_, h⟩ := h
    rcases h with ⟨he, hw⟩ | ⟨he, hw⟩
    · by_cases h2 : W.testBit e.2 = true
      · obtain ⟨e', he', hc⟩ := walk_cut W es _ v hw h2 hv
        exact ⟨e', List.mem_cons_of_mem _ he', hc⟩
      · refine ⟨e, List.mem_cons_self .., ?_⟩
        simp only [cutI, he, hu]; simpa using h2
    · by_cases h1 : W.testBit e.1 = true
      · obtain ⟨e', he', hc⟩ := walk_cut W es _ v hw h1 hv
        exact ⟨e', List.mem_cons_of_mem _ he', hc⟩
      · refine ⟨e, List.mem_cons_self .., ?_⟩
        simp only [cutI, he, hu]; simpa using h1

/-- **Valid cut.** For any tile set `W` (in particular `greedy A`), every path through the
    network that enters at a boundary leg `b₀` of the region, walks along internal edges `es`,
    and leaves at a boundary leg `b₁` outside the region, crosses the cut: `b₀` is cut, or
    `b₁` is cut, or one of the internal edges of the walk is cut. -/
theorem cut_separates (A W : Nat) (b₀ b₁ : Nat × Nat) (h₀ : A.testBit b₀.1 = true)
    (h₁ : A.testBit b₁.1 = false) (es : List (Nat × Nat)) (hw : N.IsWalk es b₀.2 b₁.2) :
    cutB A W b₀ = true ∨ cutB A W b₁ = true ∨ ∃ e ∈ es, cutI W e = true := by
  by_cases hu : W.testBit b₀.2 = true
  · by_cases hv : W.testBit b₁.2 = true
    · right; left; simp [cutB, hv, h₁]
    · right; right; exact N.walk_cut W es _ _ hw hu (by simpa using hv)
  · left; simp [cutB, h₀]; simpa using hu

/-- with nothing absorbed, the cut is the region's own legs -/
theorem cutSize_zero (A : Nat) : N.cutSize A 0 = N.regionSize A := by
  have h1 : N.internal.countP (cutI 0) = 0 :=
    List.countP_eq_zero.mpr (fun e _ => by simp [cutI])
  have h2 : N.bdy.countP (cutB A 0) = N.bdy.countP (fun b => A.testBit b.1) :=
    List.countP_congr (fun b _ => by simp [cutB])
  simp only [cutSize, regionSize, h1, h2, Nat.zero_add]

/-! ## Each absorption shortens the cut by 2·held − deg ≥ 0 -/

/-- no internal edge joins a tile to itself -/
def NoSelfLoop : Prop := ∀ e ∈ N.internal, e.1 ≠ e.2

/-- **Cut update.** Absorbing a tile `t` (not yet absorbed) changes the cut length by
    `deg t − 2·held t`: `cut' + 2·held = cut + deg`. -/
theorem cutSize_step (hN : N.NoSelfLoop) (A W t : Nat) (ht : W.testBit t = false) :
    N.cutSize A (W ||| 2 ^ t) + 2 * N.held A W t = N.cutSize A W + N.deg t := by
  have hI := countP_lin N.internal (cutI (W ||| 2 ^ t)) (fun e => e.1 == t && W.testBit e.2)
    (fun e => e.2 == t && W.testBit e.1) (cutI W) (fun e => e.1 == t) (fun e => e.2 == t)
    (fun e he => by
      obtain ⟨a, b⟩ := e
      have hne : a ≠ b := hN _ he
      simp only [cutI, testBit_insert]
      by_cases h1 : a = t
      · subst h1
        have h2 : ¬ b = a := Ne.symm hne
        cases W.testBit b <;> simp [ht, h2, hne]
      · by_cases h2 : b = t
        · subst h2
          have h1' : ¬ b = a := Ne.symm hne
          cases W.testBit a <;> simp [ht, h1, h1']
        · have h1' : ¬ t = a := fun h => h1 h.symm
          have h2' : ¬ t = b := fun h => h2 h.symm
          have e1 : (a == t) = false := by
            cases h : a == t
            · rfl
            · exact absurd (beq_iff_eq.mp h) h1
          have e2 : (b == t) = false := by
            cases h : b == t
            · rfl
            · exact absurd (beq_iff_eq.mp h) h2
          cases W.testBit a <;> cases W.testBit b <;> simp [e1, e2, h1', h2'])
  have hB := countP_lin2 N.bdy (cutB A (W ||| 2 ^ t)) (fun b => b.2 == t && A.testBit b.1)
    (cutB A W) (fun b => b.2 == t)
    (fun b _ => by
      obtain ⟨l, u⟩ := b
      simp only [cutB, testBit_insert]
      by_cases h2 : u = t
      · subst h2
        cases A.testBit l <;> simp [ht]
      · have h2' : ¬ t = u := fun h => h2 h.symm
        have e2 : (u == t) = false := by
          cases h : u == t
          · rfl
          · exact absurd (beq_iff_eq.mp h) h2
        cases W.testBit u <;> cases A.testBit l <;> simp [e2, h2'])
  unfold cutSize held deg
  omega

/-- a greedy move never lengthens the cut -/
theorem cutSize_le_of_step (hN : N.NoSelfLoop) {A W W' : Nat} (h : N.Step A W W') :
    N.cutSize A W' ≤ N.cutSize A W := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [absorbable_spec] at ht
  have := N.cutSize_step hN A W t ht.2.1
  omega

/-- **The greedy cut is never longer than the region.** -/
theorem greedy_cut_le (hN : N.NoSelfLoop) (A : Nat) : N.cutSize A (N.greedy A) ≤ N.regionSize A := by
  rw [← N.cutSize_zero A]
  have h := N.greedy_reach A
  generalize N.greedy A = W at h ⊢
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (N.cutSize_le_of_step hN hs) ih

end Net
end HappyQEC.Greedy
