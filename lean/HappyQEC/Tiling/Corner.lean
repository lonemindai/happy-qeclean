/-
  HappyQEC/Tiling/Corner.lean — the curvature lemma NoInteriorMax.

  **The corner-level mosaic for every radius, tied to the leg-level `patch r`.**

  `vpatch r` lists, for every tile `t < (patch r).nT`, its six corners `c₀ … c₅`; leg `l` of tile
  `t` is the edge from corner `l` to corner `l + 1 (mod 6)`, the same leg numbering as `patch r`.
  Corner numbering: the corners of radius `r` keep their ids at radius `r + 1`, and the new
  boundary corners of radius `r + 1` get the next ids `nv, nv + 1, …` in boundary order. So the
  boundary corners of `vpatch (r+1)` are exactly the ids `≥ (vpatch r).nv`.

  New ring tiles (block of new boundary positions starting at `p`, `w j = nv + j mod N`):
    edge tile across boundary leg `(t, l)`: `[κ t (l+1), κ t l, w p, w (p+1), w (p+2), w (p+3)]`
    vertex tile at the start corner of `(t, l)`: `[w (p+4), κ t l, w p, w (p+1), w (p+2), w (p+3)]`
  where `κ` is the radius-`r` corner function. This is the instrument's `vertex_tiling`
  (tools/wall3_rt.py) up to renaming of the new corners.

  Main theorem `vpatch_tied (r)`: for every `r`, `vpatch r` is a corner labelling of `patch r`:
  same tiles; six distinct corners per tile, all `< nv`; boundary leg `i` runs from corner
  `nv − n + i` to corner `nv − n + (i+1) mod n` (n = number of boundary legs; so the boundary
  corners are distinct and fresh); and every glued leg pair of `patch r` joins the same two
  corners in opposite directions.
-/
import HappyQEC.Tiling.Patch
import HappyQEC.Tiling.Order
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD

set_option autoImplicit false

namespace HappyQEC.Tiling

/-- A corner-level patch: corners `0 … nv-1`; `tiles[t]` = the six corners of tile `t`. -/
structure VPatch where
  nv : ℕ
  tiles : List (List ℕ)
  deriving DecidableEq, Repr

/-- Corner `l mod 6` of tile `t` in a list of corner lists. -/
def cornerL (R : List (List ℕ)) (t l : ℕ) : ℕ := (R.getD t []).getD (l % 6) 0

/-- Corner `l mod 6` of tile `t`; leg `l` of tile `t` runs from `corner t l` to `corner t (l+1)`. -/
def VPatch.corner (V : VPatch) (t l : ℕ) : ℕ := cornerL V.tiles t l

/-- New boundary corner at position `j` (cyclic, `N` positions, ids from `base`). -/
def wc (base N j : ℕ) : ℕ := base + j % N

/-- Corner lists of the ring tiles, in ring order, for the boundary legs `bs`; `p` = position
    of the first new boundary leg of this stretch of the ring. -/
def ringCorners (κ : ℕ → ℕ → ℕ) (base N : ℕ) : ℕ → List BLeg → List (List ℕ)
  | _, [] => []
  | p, (t, l, k) :: bs =>
    if k = 1 then
      [wc base N (p + 4), κ t l, wc base N (p + 0), wc base N (p + 1), wc base N (p + 2), wc base N (p + 3)] ::
      [κ t (l + 1), κ t l, wc base N (p + 4), wc base N (p + 5), wc base N (p + 6), wc base N (p + 7)] ::
      ringCorners κ base N (p + 7) bs
    else
      [κ t (l + 1), κ t l, wc base N (p + 0), wc base N (p + 1), wc base N (p + 2), wc base N (p + 3)] ::
      ringCorners κ base N (p + 3) bs

/-- **One layer at the corner level**, from the leg-level patch `P` and its corner patch `V`. -/
def vstep (P : Patch) (V : VPatch) : VPatch where
  nv := V.nv + (step P).bnd.length
  tiles := V.tiles ++ ringCorners V.corner V.nv (step P).bnd.length 0 P.bnd

/-- Radius 0: one hexagon with corners `0 … 5`. -/
def vcentre : VPatch := ⟨6, [[0, 1, 2, 3, 4, 5]]⟩

/-- **The corner-level radius-`r` mosaic**, for every `r`. -/
def vpatch : ℕ → VPatch
  | 0 => vcentre
  | r + 1 => vstep (patch r) (vpatch r)

/-- `V` is a corner labelling of the leg-level patch `P` (see the module docstring). -/
structure Tied (P : Patch) (V : VPatch) : Prop where
  len : V.tiles.length = P.nT
  shape : ∀ T ∈ V.tiles, T.length = 6 ∧ T.Nodup ∧ ∀ c ∈ T, c < V.nv
  six : 6 ≤ P.bnd.length
  room : P.bnd.length ≤ V.nv
  bnd : ∀ i (h : i < P.bnd.length),
    V.corner P.bnd[i].1 P.bnd[i].2.1 = V.nv - P.bnd.length + i ∧
    V.corner P.bnd[i].1 (P.bnd[i].2.1 + 1) = V.nv - P.bnd.length + (i + 1) % P.bnd.length
  glue : ∀ q ∈ P.internal,
    V.corner q.1 q.2.1 = V.corner q.2.2.1 (q.2.2.2 + 1) ∧
    V.corner q.1 (q.2.1 + 1) = V.corner q.2.2.1 q.2.2.2

/-! ## Arithmetic helpers -/

lemma mod_ne_of_lt {N a b : ℕ} (p : ℕ) (hab : a < b) (hb : b < N) : (p + a) % N ≠ (p + b) % N := by
  intro h
  have h1 : a ≡ b [MOD N] := Nat.ModEq.add_left_cancel' p h
  have := Nat.ModEq.eq_of_lt_of_lt h1 (by omega) hb
  omega

lemma wc_lt {base N j : ℕ} (hN : 0 < N) : wc base N j < base + N := by
  unfold wc; have := Nat.mod_lt j hN; omega

lemma wc_ge (base N j : ℕ) : base ≤ wc base N j := by unfold wc; omega

/-! ## Lengths -/

lemma ringCorners_length (κ : ℕ → ℕ → ℕ) (base N : ℕ) :
    ∀ (p : ℕ) (bs : List BLeg), (ringCorners κ base N p bs).length = (ringOf bs).length
  | _, [] => by simp [ringCorners, ringOf]
  | p, (t, l, k) :: bs => by
    by_cases hk : k = 1
    · simp [ringCorners, ringOf, hk, ringCorners_length κ base N (p + 7) bs]
    · simp [ringCorners, ringOf, hk, ringCorners_length κ base N (p + 3) bs]

/-- Number of new boundary positions used by the stretch `bs`. -/
lemma outerOf_ringOf_length (i : ℕ) (bs : List BLeg) :
    (outerOf i (ringOf bs)).length = 4 * nOnes bs + 3 * bs.length := by
  rw [outerOf_length, nV_ringOf, nE_ringOf]

/-! ## Outer legs: corners are the new boundary corners in order -/

lemma cornerL_cons_cons (A B : List ℕ) (R : List (List ℕ)) (t l : ℕ) (ht : 2 ≤ t) :
    cornerL (A :: B :: R) t l = cornerL R (t - 2) l := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  simp [cornerL]

lemma cornerL_cons (A : List ℕ) (R : List (List ℕ)) (t l : ℕ) (ht : 1 ≤ t) :
    cornerL (A :: R) t l = cornerL R (t - 1) l := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp [cornerL]

theorem outer_corners (κ : ℕ → ℕ → ℕ) (base N : ℕ) :
    ∀ (bs : List BLeg) (id p j : ℕ) (b : BLeg), (outerOf id (ringOf bs))[j]? = some b →
      id ≤ b.1 ∧ cornerL (ringCorners κ base N p bs) (b.1 - id) b.2.1 = wc base N (p + j) ∧
        cornerL (ringCorners κ base N p bs) (b.1 - id) (b.2.1 + 1) = wc base N (p + j + 1)
  | [], _, _, _, _, h => by simp [ringOf, outerOf] at h
  | (t, l, k) :: bs, id, p, j, b, h => by
    by_cases hk : k = 1
    · simp only [ringOf, hk, ite_true, List.cons_append, List.nil_append, outerOf, outer,
        List.cons_append, List.nil_append] at h
      simp only [ringCorners, hk, ite_true]
      by_cases hj : j < 7
      · interval_cases j <;> simp at h <;> subst h <;> simp [cornerL, wc]
      · have h' : (outerOf (id + 1 + 1) (ringOf bs))[j - 7]? = some b := by
          have : j = (j - 7) + 7 := by omega
          rw [this] at h; simpa using h
        obtain ⟨h1, h2, h3⟩ := outer_corners κ base N bs (id + 1 + 1) (p + 7) (j - 7) b h'
        refine ⟨by omega, ?_, ?_⟩
        · rw [cornerL_cons_cons _ _ _ _ _ (by omega)]
          have : b.1 - id - 2 = b.1 - (id + 1 + 1) := by omega
          rw [this, h2]; congr 1; omega
        · rw [cornerL_cons_cons _ _ _ _ _ (by omega)]
          have : b.1 - id - 2 = b.1 - (id + 1 + 1) := by omega
          rw [this, h3]; congr 1; omega
    · simp only [ringOf, hk, ite_false, List.cons_append, List.nil_append, outerOf, outer] at h
      simp only [ringCorners, hk, ite_false]
      by_cases hj : j < 3
      · interval_cases j <;> simp at h <;> subst h <;> simp [cornerL, wc]
      · have h' : (outerOf (id + 1) (ringOf bs))[j - 3]? = some b := by
          have : j = (j - 3) + 3 := by omega
          rw [this] at h; simpa using h
        obtain ⟨h1, h2, h3⟩ := outer_corners κ base N bs (id + 1) (p + 3) (j - 3) b h'
        refine ⟨by omega, ?_, ?_⟩
        · rw [cornerL_cons _ _ _ _ (by omega)]
          have : b.1 - id - 1 = b.1 - (id + 1) := by omega
          rw [this, h2]; congr 1; omega
        · rw [cornerL_cons _ _ _ _ (by omega)]
          have : b.1 - id - 1 = b.1 - (id + 1) := by omega
          rw [this, h3]; congr 1; omega


/-! ## Inward gluings -/

theorem inward_corners (κ : ℕ → ℕ → ℕ) (base N : ℕ) :
    ∀ (bs : List BLeg) (id p : ℕ) (q : ℕ × ℕ × ℕ × ℕ), q ∈ inwardOf id (ringOf bs) →
      id ≤ q.2.2.1 ∧ q.2.2.2 = 0 ∧
        cornerL (ringCorners κ base N p bs) (q.2.2.1 - id) 0 = κ q.1 (q.2.1 + 1) ∧
        cornerL (ringCorners κ base N p bs) (q.2.2.1 - id) 1 = κ q.1 q.2.1
  | [], _, _, _, h => by simp [ringOf, inwardOf] at h
  | (t, l, k) :: bs, id, p, q, h => by
    by_cases hk : k = 1
    · simp only [ringOf, hk, ite_true, List.cons_append, List.nil_append, inwardOf,
        List.mem_cons] at h
      simp only [ringCorners, hk, ite_true]
      rcases h with rfl | h
      · simp [cornerL]
      · obtain ⟨h1, h2, h3, h4⟩ := inward_corners κ base N bs (id + 1 + 1) (p + 7) q h
        have e : q.2.2.1 - id - 2 = q.2.2.1 - (id + 1 + 1) := by omega
        refine ⟨by omega, h2, ?_, ?_⟩
        · rw [cornerL_cons_cons _ _ _ _ _ (by omega), e, h3]
        · rw [cornerL_cons_cons _ _ _ _ _ (by omega), e, h4]
    · simp only [ringOf, hk, ite_false, List.cons_append, List.nil_append, inwardOf,
        List.mem_cons] at h
      simp only [ringCorners, hk, ite_false]
      rcases h with rfl | h
      · simp [cornerL]
      · obtain ⟨h1, h2, h3, h4⟩ := inward_corners κ base N bs (id + 1) (p + 3) q h
        have e : q.2.2.1 - id - 1 = q.2.2.1 - (id + 1) := by omega
        refine ⟨by omega, h2, ?_, ?_⟩
        · rw [cornerL_cons _ _ _ _ (by omega), e, h3]
        · rw [cornerL_cons _ _ _ _ (by omega), e, h4]

/-! ## Radial gluings: consecutive ring tiles -/

/-- Ring tile `a` is glued by its right radial leg to leg 1 of ring tile `b`. -/
def RadOK (a b : RT × List ℕ) : Prop :=
  a.2.getD (rightLeg a.1 % 6) 0 = b.2.getD 2 0 ∧ a.2.getD ((rightLeg a.1 + 1) % 6) 0 = b.2.getD 1 0

lemma ringCorners_head (κ : ℕ → ℕ → ℕ) (base N p : ℕ) (b : BLeg) (bs : List BLeg) :
    ∃ x T rest, List.zip (ringOf (b :: bs)) (ringCorners κ base N p (b :: bs)) = (x, T) :: rest ∧
      T.getD 1 0 = κ b.1 b.2.1 ∧ T.getD 2 0 = wc base N (p + 0) := by
  obtain ⟨t, l, k⟩ := b
  by_cases hk : k = 1 <;> simp [ringOf, ringCorners, hk]

/-- Old boundary chain: the end corner of each leg is the start corner of the next. -/
def OldRel (κ : ℕ → ℕ → ℕ) (b b' : BLeg) : Prop := κ b.1 (b.2.1 + 1) = κ b'.1 b'.2.1

/-- New boundary positions used by a stretch of old boundary legs. -/
def outLen (bs : List BLeg) : ℕ := 4 * nOnes bs + 3 * bs.length

/-- **Radial chain.** Consecutive ring tiles are glued radially, and so is the last tile of the
    stretch to the tile `nxt` that follows it. -/
theorem ring_chain (κ : ℕ → ℕ → ℕ) (base N : ℕ) :
    ∀ (bs : List BLeg) (p : ℕ) (nxt : RT × List ℕ) (bn : BLeg),
      List.IsChain (OldRel κ) (bs ++ [bn]) →
      nxt.2.getD 2 0 = wc base N (p + outLen bs) → nxt.2.getD 1 0 = κ bn.1 bn.2.1 →
      List.IsChain RadOK (List.zip (ringOf bs) (ringCorners κ base N p bs) ++ [nxt])
  | [], _, _, _, _, _, _ => by simp [ringOf, ringCorners]
  | (t, l, k) :: bs, p, nxt, bn, hc, h2, h1 => by
    have hc' : List.IsChain (OldRel κ) (bs ++ [bn]) := by
      rw [List.cons_append] at hc; exact (List.isChain_cons.mp hc).2
    -- the old chain from (t,l,k) to the next old leg
    have hnext : ∀ b' ∈ (bs ++ [bn]).head?, κ t (l + 1) = κ b'.1 b'.2.1 := by
      rw [List.cons_append] at hc; exact (List.isChain_cons.mp hc).1
    -- the stretch after (t,l,k), extended by nxt, starts with a tile glued at its leg 1 and 2
    have hhead : ∀ q : ℕ, ∀ y ∈ (List.zip (ringOf bs) (ringCorners κ base N q bs) ++ [nxt]).head?,
        q + outLen bs = q + outLen bs → (bs = [] → q = p + outLen [(t, l, k)]) →
        y.2.getD 2 0 = wc base N (q + 0) ∧ ∃ b' ∈ (bs ++ [bn]).head?, y.2.getD 1 0 = κ b'.1 b'.2.1 := by
      intro q y hy _ hq
      cases bs with
      | nil =>
        simp only [ringOf, ringCorners, List.zip_nil_left, List.nil_append, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hy
        subst hy
        refine ⟨?_, bn, by simp, h1⟩
        rw [h2, hq rfl]; simp [outLen, nOnes]
      | cons b' bs' =>
        obtain ⟨x, T, rest, hz, hT1, hT2⟩ := ringCorners_head κ base N q b' bs'
        rw [hz] at hy
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact ⟨hT2, b', by simp, hT1⟩
    by_cases hk : k = 1
    · simp only [ringOf, hk, ite_true, List.cons_append, List.nil_append, ringCorners,
        List.zip_cons_cons]
      have ih := ring_chain κ base N bs (p + 7) nxt bn hc'
        (by rw [h2]; simp only [outLen, nOnes, hk, ite_true, List.length_cons]; congr 1; omega) h1
      rw [List.isChain_cons_cons]
      refine ⟨⟨by simp [rightLeg], by simp [rightLeg]⟩, ?_⟩
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, ih⟩
      obtain ⟨hy2, b', hb', hy1⟩ := hhead (p + 7) y hy rfl
        (fun h => by subst h; simp [outLen, nOnes, hk])
      refine ⟨by rw [hy2]; simp [rightLeg], ?_⟩
      simp only [rightLeg, hy1]; exact hnext b' hb'
    · simp only [ringOf, hk, ite_false, List.cons_append, List.nil_append, ringCorners,
        List.zip_cons_cons]
      have ih := ring_chain κ base N bs (p + 3) nxt bn hc'
        (by rw [h2]; simp only [outLen, nOnes, hk, ite_false, List.length_cons]; congr 1; omega) h1
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, ih⟩
      obtain ⟨hy2, b', hb', hy1⟩ := hhead (p + 3) y hy rfl
        (fun h => by subst h; simp [outLen, nOnes, hk])
      refine ⟨by rw [hy2]; simp [rightLeg], ?_⟩
      simp only [rightLeg, hy1]; exact hnext b' hb'


/-! ## Shapes of the new tiles -/

lemma wne {base N p a b : ℕ} (hab : a < b) (hb : b < N) : wc base N (p + a) ≠ wc base N (p + b) := by
  unfold wc; have := mod_ne_of_lt p hab hb; omega

theorem ring_shape (κ : ℕ → ℕ → ℕ) (base N : ℕ) (hN : 8 ≤ N) :
    ∀ (bs : List BLeg) (p : ℕ),
      (∀ b ∈ bs, κ b.1 b.2.1 < base ∧ κ b.1 (b.2.1 + 1) < base ∧ κ b.1 b.2.1 ≠ κ b.1 (b.2.1 + 1)) →
      ∀ T ∈ ringCorners κ base N p bs, T.length = 6 ∧ T.Nodup ∧ ∀ c ∈ T, c < base + N
  | [], _, _, T, hT => by simp [ringCorners] at hT
  | (t, l, k) :: bs, p, hb, T, hT => by
    obtain ⟨h0, h1, h01⟩ := hb (t, l, k) (by simp)
    simp only at h0 h1 h01
    have hb' : ∀ b ∈ bs, κ b.1 b.2.1 < base ∧ κ b.1 (b.2.1 + 1) < base ∧
        κ b.1 b.2.1 ≠ κ b.1 (b.2.1 + 1) := fun b h => hb b (by simp [h])
    have hw : ∀ j, wc base N j < base + N := fun j => wc_lt (by omega)
    have hg : ∀ j, base ≤ wc base N j := fun j => wc_ge base N j
    by_cases hk : k = 1
    · simp only [ringCorners, hk, ite_true, List.mem_cons] at hT
      rcases hT with rfl | rfl | hT
      · refine ⟨by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          repeat' constructor
          all_goals first
            | (apply wne <;> omega)
            | (apply Ne.symm; apply wne <;> omega)
            | (apply ne_of_lt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_lt; exact lt_of_lt_of_le h1 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h1 (hg _))
            | exact h01
            | exact h01.symm
            | exact fun h => h
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hw _ | omega
      · refine ⟨by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          repeat' constructor
          all_goals first
            | (apply wne <;> omega)
            | (apply Ne.symm; apply wne <;> omega)
            | (apply ne_of_lt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_lt; exact lt_of_lt_of_le h1 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h1 (hg _))
            | exact h01
            | exact h01.symm
            | exact fun h => h
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hw _ | omega
      · exact ring_shape κ base N hN bs (p + 7) hb' T hT
    · simp only [ringCorners, hk, ite_false, List.mem_cons] at hT
      rcases hT with rfl | hT
      · refine ⟨by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          repeat' constructor
          all_goals first
            | (apply wne <;> omega)
            | (apply Ne.symm; apply wne <;> omega)
            | (apply ne_of_lt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_lt; exact lt_of_lt_of_le h1 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h0 (hg _))
            | (apply ne_of_gt; exact lt_of_lt_of_le h1 (hg _))
            | exact h01
            | exact h01.symm
            | exact fun h => h
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hw _ | omega
      · exact ring_shape κ base N hN bs (p + 3) hb' T hT


/-! ## One layer preserves the tie -/

lemma cornerL_append_left (L R : List (List ℕ)) (t l : ℕ) (h : t < L.length) :
    cornerL (L ++ R) t l = cornerL L t l := by
  simp [cornerL, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma cornerL_append_right (L R : List (List ℕ)) (t l : ℕ) (h : L.length ≤ t) :
    cornerL (L ++ R) t l = cornerL R (t - L.length) l := by
  simp [cornerL, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

lemma succ_mod_ne {n i : ℕ} (hi : i < n) (h2 : 2 ≤ n) : (i + 1) % n ≠ i := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = n := by omega
    rw [this, Nat.mod_self]; omega

/-- Radial gluing of ring tile `j` to ring tile `j + 1 (mod m)`, every `j`. -/
lemma radial_all (κ : ℕ → ℕ → ℕ) (base N : ℕ) (bs : List BLeg) (hne : bs ≠ [])
    (hc : List.IsChain (OldRel κ) (bs ++ [bs.head hne])) (hN : outLen bs = N) :
    ∀ j (hj : j < (ringOf bs).length),
      RadOK ((ringOf bs)[j], (ringCorners κ base N 0 bs).getD j [])
        ((ringOf bs).getD ((j + 1) % (ringOf bs).length) .V,
          (ringCorners κ base N 0 bs).getD ((j + 1) % (ringOf bs).length) []) := by
  intro j hj
  obtain ⟨b0, bs', rfl⟩ : ∃ b0 bs', bs = b0 :: bs' := List.exists_cons_of_ne_nil hne
  obtain ⟨x, T, rest, hz, hT1, hT2⟩ := ringCorners_head κ base N 0 b0 bs'
  have hch := ring_chain κ base N (b0 :: bs') 0 (x, T) b0 (by simpa using hc)
    (by rw [hT2, hN]; simp [wc]) hT1
  set Z := List.zip (ringOf (b0 :: bs')) (ringCorners κ base N 0 (b0 :: bs')) with hZ
  have hlen : (ringCorners κ base N 0 (b0 :: bs')).length = (ringOf (b0 :: bs')).length :=
    ringCorners_length κ base N 0 (b0 :: bs')
  have hZlen : Z.length = (ringOf (b0 :: bs')).length := by simp [Z, hlen]
  have hZj : ∀ i (hi : i < (ringOf (b0 :: bs')).length),
      Z[i]'(by omega) = ((ringOf (b0 :: bs'))[i], (ringCorners κ base N 0 (b0 :: bs')).getD i []) := by
    intro i hi
    simp [Z, List.getElem?_eq_getElem (show i < (ringCorners κ base N 0 (b0 :: bs')).length by omega)]
  have hc' := List.isChain_iff_getElem.mp hch j (by simp; omega)
  have hl : (Z ++ [(x, T)])[j]'(by simp; omega) = Z[j]'(by omega) :=
    List.getElem_append_left (by omega)
  rw [hl, hZj j hj] at hc'
  rcases Nat.lt_or_ge (j + 1) (ringOf (b0 :: bs')).length with h | h
  · have hr : (Z ++ [(x, T)])[j + 1]'(by simp; omega) = Z[j + 1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hr, hZj (j + 1) h] at hc'
    rw [Nat.mod_eq_of_lt h, List.getD_eq_getElem _ _ h]
    exact hc'
  · have he : j + 1 = (ringOf (b0 :: bs')).length := by omega
    have hr : (Z ++ [(x, T)])[j + 1]'(by simp; omega) = (x, T) := by
      rw [List.getElem_append_right (by omega)]; simp [hZlen, he]
    rw [hr] at hc'
    have hZ0 : Z[0]'(by omega) = (x, T) := by simp [hz]
    have h0 := hZj 0 (by omega)
    rw [hZ0] at h0
    have e1 : (ringOf (b0 :: bs')).getD 0 RT.V = x := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact (Prod.mk.inj h0).1.symm
    have e2 : (ringCorners κ base N 0 (b0 :: bs')).getD 0 [] = T := (Prod.mk.inj h0).2.symm
    rw [he, Nat.mod_self, e1, e2]
    exact hc'

theorem tied_step (P : Patch) (V : VPatch) (hT : Tied P V) (hok : TilesOK P) :
    Tied (step P) (vstep P V) := by
  have hNdef : (step P).bnd.length = outLen P.bnd := by
    simp [step, outerOf_ringOf_length, outLen]
  set N := (step P).bnd.length with hNN
  have h6 := hT.six
  have hroom := hT.room
  have hN18 : 3 * P.bnd.length ≤ N := by rw [hNdef]; unfold outLen; omega
  set R := ringCorners V.corner V.nv N 0 P.bnd with hR
  have hRlen : R.length = (ringOf P.bnd).length := ringCorners_length _ _ _ _ _
  have hvt : (vstep P V).tiles = V.tiles ++ R := rfl
  have hold : ∀ t l, t < P.nT → (vstep P V).corner t l = V.corner t l := by
    intro t l ht; simp only [VPatch.corner, hvt]; rw [cornerL_append_left _ _ _ _ (by rw [hT.len]; exact ht)]
  have hnew : ∀ t l, P.nT ≤ t → (vstep P V).corner t l = cornerL R (t - P.nT) l := by
    intro t l ht; simp only [VPatch.corner, hvt]
    rw [cornerL_append_right _ _ _ _ (by rw [hT.len]; exact ht), hT.len]
  -- old boundary corners
  have hκ : ∀ b ∈ P.bnd, V.corner b.1 b.2.1 < V.nv ∧ V.corner b.1 (b.2.1 + 1) < V.nv ∧
      V.corner b.1 b.2.1 ≠ V.corner b.1 (b.2.1 + 1) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨e1, e2⟩ := hT.bnd i hi
    have := Nat.mod_lt (i + 1) (show 0 < P.bnd.length by omega)
    have := succ_mod_ne hi (by omega)
    rw [e1, e2]; omega
  have hchain : List.IsChain (OldRel V.corner) (P.bnd ++ [P.bnd.head (by
      intro h; rw [h] at h6; simp at h6)]) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    have hi' : i < P.bnd.length := by omega
    rw [List.getElem_append_left hi']
    obtain ⟨e1, e2⟩ := hT.bnd i hi'
    unfold OldRel; rw [e2]
    rcases Nat.lt_or_ge (i + 1) P.bnd.length with h | h
    · rw [List.getElem_append_left h, (hT.bnd (i + 1) h).1, Nat.mod_eq_of_lt h]
    · have he : i + 1 = P.bnd.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [he, Nat.sub_self, List.getElem_singleton, Nat.mod_self]
      rw [List.head_eq_getElem, (hT.bnd 0 (by omega)).1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- len
    simp only [vstep, step, List.length_append, hT.len]
    rw [ringCorners_length]
  · -- shape
    intro T hTm
    rw [hvt, List.mem_append] at hTm
    rcases hTm with hTm | hTm
    · obtain ⟨a, b, c⟩ := hT.shape T hTm
      exact ⟨a, b, fun x hx => by have := c x hx; simp only [vstep]; omega⟩
    · have := ring_shape V.corner V.nv N (by omega) P.bnd 0 hκ T hTm
      simpa [vstep] using this
  · -- six
    omega
  · -- room
    simp only [vstep]; omega
  · -- boundary corners
    intro j hj
    have hb : (outerOf P.nT (ringOf P.bnd))[j]? = some (step P).bnd[j] := by
      simp [step]
    obtain ⟨hid, hs, he⟩ := outer_corners V.corner V.nv N P.bnd P.nT 0 j _ hb
    have hjN : j < N := hj
    rw [hnew _ _ hid, hnew _ _ hid, hs, he, show (vstep P V).nv = V.nv + N from rfl]
    unfold wc
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hjN]
    rw [← hNN]
    constructor <;> omega
  · -- gluings
    intro q hq
    simp only [step, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨h1, h2⟩ := hok.2 q hq
      rw [hold _ _ h1, hold _ _ h1, hold _ _ h2, hold _ _ h2]
      exact hT.glue q hq
    · obtain ⟨hid, h0, hc0, hc1⟩ := inward_corners V.corner V.nv N P.bnd P.nT 0 q hq
      obtain ⟨_, _, hin⟩ := mem_inwardOf hq
      obtain ⟨b, hbm, hbe⟩ := inFst_ringOf_mem hin
      have hq1 : q.1 < P.nT := by have := hok.1 b hbm; simp only at hbe; omega
      rw [hold _ _ hq1, hold _ _ hq1, hnew _ _ hid, hnew _ _ hid, h0]
      exact ⟨hc1.symm, hc0.symm⟩
    · simp only [radialOf, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have hm : 0 < (ringOf P.bnd).length := by omega
      have hrad := radial_all V.corner V.nv N P.bnd (by intro h; rw [h] at h6; simp at h6)
        hchain hNdef.symm j hj
      obtain ⟨r1, r2⟩ := hrad
      simp only
      rw [hnew _ _ (by omega), hnew _ _ (by omega), hnew _ _ (by omega), hnew _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, cornerL]
      rw [List.getD_eq_getElem _ _ hj]
      refine ⟨?_, ?_⟩
      · rw [r1]
      · rw [r2]

/-- Radius 0. -/
theorem tied_zero : Tied (patch 0) (vpatch 0) where
  len := by decide
  shape := by decide
  six := by decide
  room := by decide
  bnd := by decide
  glue := by decide

/-- **The corner-level mosaic is tied to the leg-level `patch r`, for every `r`.** -/
theorem vpatch_tied (r : ℕ) : Tied (patch r) (vpatch r) := by
  induction r with
  | zero => exact tied_zero
  | succ r ih => exact tied_step _ _ ih (tilesOK_patch r)

end HappyQEC.Tiling
