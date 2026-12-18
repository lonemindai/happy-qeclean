/-
  HappyQEC/Tiling/T1/Cover.lean — the Lean patch is the {6,4} tiling.

  The legs of the frozen recipe `patch r` are sent into the {6,4} tiling of `HappyQEC/Tiling/T1/Tiling64.lean`
  (`dart (tau r)`), layer by layer, and for every radius `r`:
  * glued legs go to darts across one side (`… * gs`), the next leg on a tile to the next dart on
    the hexagon (`… * ga`): the map is a map of tilings;
  * the image is exactly the radius-`r` ball `Ball64 r`.
-/
import HappyQEC.Tiling.T1.Fan
import HappyQEC.Tiling.T1.Tiling64

set_option autoImplicit false

namespace HappyQEC.Tiling.T1
open HappyQEC.Tiling

/-! ## The map -/

/-- Dart of leg `x = (tile, leg)`, given the dart `τ t` of leg 0 of each tile. -/
def dart (τ : ℕ → G64) (x : ℕ × ℕ) : G64 := τ x.1 * ga ^ x.2

/-- Leg 0 of the edge tile glued to boundary leg `(tb, lb)`: across that side. -/
def eDart (τ : ℕ → G64) : RT → G64
  | .E tb lb => τ tb * ga ^ lb * gs
  | .V => 1

/-- One layer: old tiles keep their dart; an edge tile goes across its boundary leg; a vertex tile
    is placed from the edge tile before it in the ring (its leg 1 across that tile's leg 5). -/
def tauStep (P : Patch) (τ : ℕ → G64) (t : ℕ) : G64 :=
  if t < P.nT then τ t else
    match (ringOf P.bnd).getD (t - P.nT) .V with
    | .E tb lb => τ tb * ga ^ lb * gs
    | .V => eDart τ ((ringOf P.bnd).getD ((t - P.nT + (ringOf P.bnd).length - 1) %
        (ringOf P.bnd).length) .V) * ga ^ 5 * gs * ga⁻¹

/-- Dart of leg 0 of every tile of `patch r`. -/
def tau : ℕ → ℕ → G64
  | 0 => fun _ => 1
  | r + 1 => tauStep (patch r) (tau r)

theorem tauStep_old (P : Patch) (τ : ℕ → G64) (t : ℕ) (h : t < P.nT) : tauStep P τ t = τ t := by
  simp [tauStep, h]

theorem tauStep_E (P : Patch) (τ : ℕ → G64) (i tb lb : ℕ)
    (hx : (ringOf P.bnd)[i]? = some (.E tb lb)) :
    tauStep P τ (P.nT + i) = τ tb * ga ^ lb * gs := by
  have h : ¬ (P.nT + i < P.nT) := by
    have := (List.getElem?_eq_some_iff.mp hx).1; omega
  simp only [tauStep, if_neg h, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hx,
    Option.getD_some]

theorem tauStep_V (P : Patch) (τ : ℕ → G64) (i : ℕ) (hx : (ringOf P.bnd)[i]? = some .V) :
    tauStep P τ (P.nT + i) = eDart τ ((ringOf P.bnd).getD ((i + (ringOf P.bnd).length - 1) %
        (ringOf P.bnd).length) .V) * ga ^ 5 * gs * ga⁻¹ := by
  have h : ¬ (P.nT + i < P.nT) := by
    have := (List.getElem?_eq_some_iff.mp hx).1; omega
  simp only [tauStep, if_neg h, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]

theorem eDart_of {τ : ℕ → G64} {xs : List RT} {p tb lb : ℕ} (hx : xs[p]? = some (.E tb lb)) :
    eDart τ (xs.getD p .V) = τ tb * ga ^ lb * gs := by
  rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]; rfl

theorem tau_old (r t : ℕ) (h : t < (patch r).nT) : tau (r + 1) t = tau r t :=
  tauStep_old _ _ t h

theorem dart_old (r : ℕ) (x : ℕ × ℕ) (h : x.1 < (patch r).nT) :
    dart (tau (r + 1)) x = dart (tau r) x := by
  simp only [dart, tau_old r x.1 h]

theorem dart_rot (τ : ℕ → G64) (x : ℕ × ℕ) : dart τ (rot x) = dart τ x * ga := by
  simp only [dart, rot, ga_pow_mod, pow_succ, mul_assoc]

/-! ## Gluings go across one side -/

/-- Every glued edge of `P` goes across one side of the tiling. -/
def GlueOK (P : Patch) (τ : ℕ → G64) : Prop :=
  ∀ q ∈ P.internal, dart τ (q.2.2.1, q.2.2.2) = dart τ (q.1, q.2.1) * gs

theorem glued_dart {P : Patch} {τ : ℕ → G64} (h : GlueOK P τ) {x y : ℕ × ℕ} (hg : Glued P x y) :
    dart τ y = dart τ x * gs := by
  rcases hg with hg | hg
  · exact h _ hg
  · have := h _ hg
    simp only at this
    rw [this, mul_assoc, gs_mul_gs, mul_one]

theorem step_dart {P : Patch} {τ : ℕ → G64} (h : GlueOK P τ) {x y : ℕ × ℕ} (hs : Step P x y) :
    dart τ y = dart τ x * (gs * ga) := by
  obtain ⟨z, hz, rfl⟩ := hs
  rw [dart_rot, glued_dart h hz, mul_assoc]

theorem step_range {P : Patch} (hP : LegsPartition P) {x y : ℕ × ℕ} (hs : Step P x y) :
    y.1 < P.nT ∧ y.2 < 6 := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨(glued_range hP hz).2.1, Nat.mod_lt _ (by norm_num)⟩

theorem mem_inwardOf_exact {i : ℕ} {xs : List RT} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ inwardOf i xs) :
    ∃ j, ∃ hj : j < xs.length, xs[j]? = some (.E q.1 q.2.1) ∧ q.2.2.1 = i + j ∧ q.2.2.2 = 0 := by
  induction xs generalizing i with
  | nil => simp [inwardOf] at h
  | cons x xs ih =>
    cases x with
    | V =>
      simp only [inwardOf] at h
      obtain ⟨j, hj, h1, h2, h3⟩ := ih h
      exact ⟨j + 1, by simp; omega, by simpa using h1, by omega, h3⟩
    | E t l =>
      simp only [inwardOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, by simp, by simp, rfl⟩
      · obtain ⟨j, hj, h1, h2, h3⟩ := ih h
        exact ⟨j + 1, by simp; omega, by simpa using h1, by omega, h3⟩

theorem mem_radialOf_exact {n : ℕ} {xs : List RT} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ radialOf n xs) :
    ∃ j, ∃ hj : j < xs.length, q = (n + j, rightLeg xs[j], n + (j + 1) % xs.length, 1) := by
  simp only [radialOf, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩

theorem prev_of_next (m j : ℕ) (hj : j < m) : ((j + 1) % m + m - 1) % m = j := by
  rcases Nat.lt_or_ge (j + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · have : j + 1 = m := by omega
    rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem getElem_of_some' {α : Type} {l : List α} {i : ℕ} {v : α} (h : l[i]? = some v) :
    i < l.length := (List.getElem?_eq_some_iff.mp h).1

/-- **Every glued edge of `patch r` goes across one side of the {6,4} tiling.** -/
theorem glueOK_all (r : ℕ) : GlueOK (patch r) (tau r) := by
  induction r with
  | zero => intro q hq; simp [patch, centre] at hq
  | succ r ih =>
    set P := patch r with hPdef
    have hQ : patch (r + 1) = step P := rfl
    have hτ : tau (r + 1) = tauStep P (tau r) := rfl
    have hPP : LegsPartition P := legsPartition_all r
    have hok : TilesOK P := tilesOK_patch r
    have hN : NextOK P := nextOK_all r
    set bs := P.bnd with hbs
    set L := bs.length with hL
    set xs := ringOf bs with hxs
    set m := xs.length with hm
    set n := P.nT with hn
    intro q hq
    rw [hQ] at hq
    simp only [step, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · -- old edge
      have h1 := (hok.2 q hq).1
      have h2 := (hok.2 q hq).2
      rw [dart_old r (q.1, q.2.1) h1, dart_old r (q.2.2.1, q.2.2.2) h2]
      exact ih q hq
    · -- inward edge
      obtain ⟨j, hj, hxe, h1, h2⟩ := mem_inwardOf_exact hq
      obtain ⟨_, _, h3⟩ := mem_inwardOf hq
      obtain ⟨b, hbm, hbe⟩ := inFst_ringOf_mem h3
      have hq1 : q.1 < n := by have := hok.1 b hbm; simp only at hbe; omega
      rw [h1, h2, dart_old r (q.1, q.2.1) hq1]
      simp only [dart, hτ, pow_zero, mul_one]
      exact tauStep_E P (tau r) j q.1 q.2.1 hxe
    · -- radial edge
      obtain ⟨j, hj, rfl⟩ := mem_radialOf_exact hq
      simp only [dart, hτ, pow_one]
      set j' := (j + 1) % m with hj'
      have hjm : j < m := hj
      have hj'm : j' < m := Nat.mod_lt _ (by omega)
      have hjj' : (j' + m - 1) % m = j := prev_of_next m j hj
      have hL0 : 0 < L := by
        rcases Nat.eq_zero_or_pos L with h | h
        · exfalso
          have hb : bs = [] := List.length_eq_zero_iff.mp h
          have h0 : (ringOf P.bnd).length = 0 := by rw [← hbs, hb]; rfl
          omega
        · exact h
      rcases ring_pos bs j' hj'm with ⟨J, hJ, hJe⟩ | ⟨J, hJ, hk, hJv⟩
      · -- ring tile j' is the edge tile of boundary leg J
        have hxJ : xs[j']? = some (.E (bs[J]).1 (bs[J]).2.1) := by rw [hJe]; exact ringOf_epos bs J hJ
        rw [tauStep_E P (tau r) j' _ _ hxJ]
        set jp := (J + L - 1) % L with hjp
        have hjpL : jp < L := Nat.mod_lt _ hL0
        have hjpJ : (jp + 1) % L = J := prev_succ L J hJ
        have hep : xs[epos bs jp]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := ringOf_epos bs jp hjpL
        obtain ⟨hN1, hN2⟩ := hN jp hjpL
        rw [hjpJ, bAt_eq P J hJ, bAt_eq P jp hjpL] at hN1 hN2
        have hpre := prev_of_epos bs J hJ
        have hb1 : (bs[jp]).1 < n := hok.1 _ (List.getElem_mem hjpL)
        by_cases hkJ : (bs[J]).2.2 = 1
        · -- a vertex tile sits between: ring tile j is that vertex tile
          obtain ⟨hpa, hpb⟩ := hpre.1 hkJ
          have hjv : j = epos bs J - 1 := by rw [← hjj', hJe]; exact hpa
          obtain ⟨_, hV⟩ := ringOf_eposV bs J hJ hkJ
          have hxj : xs[j]? = some .V := by rw [hjv]; exact hV
          have hjlt : j < m := hj
          rw [show xs[j] = RT.V from getElem_of_some hxj hj, tauStep_V P (tau r) j hxj]
          have hpj : (j + m - 1) % m = epos bs jp := by rw [hjv]; exact hpb
          rw [hpj, eDart_of hep]
          have hlegJ := hN1 hkJ
          simp only [leg, rot, Prod.mk.injEq] at hlegJ
          rw [hlegJ.1, hlegJ.2, ga_pow_mod, pow_succ ga (bs[jp]).2.1]
          simp only [rightLeg, pow_zero, mul_one]
          have := idV
          calc tau r (bs[jp]).1 * (ga ^ (bs[jp]).2.1 * ga) * gs * ga
              = tau r (bs[jp]).1 * ga ^ (bs[jp]).2.1 * (ga * gs * ga) := by simp only [mul_assoc]
            _ = tau r (bs[jp]).1 * ga ^ (bs[jp]).2.1 * (gs * ga ^ 5 * gs * ga⁻¹ * gs) := by rw [this]
            _ = _ := by simp only [mul_assoc]
        · -- two old tiles at the vertex: ring tile j is the edge tile of boundary leg jp
          have hpa := hpre.2 hkJ
          have hje : j = epos bs jp := by rw [← hjj', hJe]; exact hpa
          have hxj : xs[j]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := by rw [hje]; exact hep
          rw [show xs[j] = RT.E (bs[jp]).1 (bs[jp]).2.1 from getElem_of_some hxj hj,
            tauStep_E P (tau r) j _ _ hxj]
          obtain ⟨c, hc, hbc⟩ := hN2 hkJ
          have hcd := glued_dart ih hc
          have hcr := (glued_range hPP hc).2
          simp only [leg] at hbc
          have hdJ : dart (tau r) ((bs[J]).1, (bs[J]).2.1) = dart (tau r) c * ga := by
            rw [hbc, dart_rot]
          rw [hcd, dart_rot] at hdJ
          simp only [dart, leg] at hdJ
          simp only [rightLeg]
          rw [show tau r (bs[J]).1 * ga ^ (bs[J]).2.1 * gs * ga =
            dart (tau r) ((bs[J]).1, (bs[J]).2.1) * gs * ga from rfl]
          simp only [dart] at hdJ ⊢
          rw [hdJ]
          have := idE
          calc tau r (bs[jp]).1 * ga ^ (bs[jp]).2.1 * ga * gs * ga * gs * ga
              = tau r (bs[jp]).1 * ga ^ (bs[jp]).2.1 * (ga * gs * ga * gs * ga) := by
                simp only [mul_assoc]
            _ = tau r (bs[jp]).1 * ga ^ (bs[jp]).2.1 * (gs * ga ^ 5 * gs) := by rw [this]
            _ = _ := by simp only [mul_assoc]
      · -- ring tile j' is a vertex tile: ring tile j is the edge tile before it
        have hxv : xs[j']? = some .V := by
          have := (ringOf_eposV bs J hJ hk).2
          rw [show epos bs J - 1 = j' by omega] at this; exact this
        rw [tauStep_V P (tau r) j' hxv, hjj']
        set jp := (J + L - 1) % L with hjp
        have hjpL : jp < L := Nat.mod_lt _ hL0
        have hpb := ((prev_of_epos bs J hJ).1 hk).2
        have hje : j = epos bs jp := by
          rw [← hjj', show j' = epos bs J - 1 by omega]; exact hpb
        have hxj : xs[j]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := by
          rw [hje]; exact ringOf_epos bs jp hjpL
        rw [eDart_of hxj, show xs[j] = RT.E (bs[jp]).1 (bs[jp]).2.1 from getElem_of_some hxj hj,
          tauStep_E P (tau r) j _ _ hxj]
        simp only [rightLeg, mul_assoc, inv_mul_cancel, mul_one]

/-! ## The image is the ball -/

/-- The darts of the legs of `patch r`. -/
def Darts (r : ℕ) : Set G64 := {g | ∃ t < (patch r).nT, ∃ l < 6, g = dart (tau r) (t, l)}

theorem dart_add (τ : ℕ → G64) (t l j : ℕ) : dart τ (t, (l + j) % 6) = dart τ (t, l) * ga ^ j := by
  simp only [dart, ga_pow_mod, pow_add, mul_assoc]

theorem darts_sub_ball (r : ℕ) : Darts r ⊆ Ball64 r := by
  induction r with
  | zero =>
    rintro g ⟨t, ht, l, hl, rfl⟩
    exact ⟨l, by simp [dart, tau]⟩
  | succ r ih =>
    rintro g ⟨t, ht, l, hl, rfl⟩
    have hPP : LegsPartition (patch r) := legsPartition_all r
    have hok : TilesOK (patch r) := tilesOK_patch r
    have hN : NextOK (patch r) := nextOK_all r
    have hτ : tau (r + 1) = tauStep (patch r) (tau r) := rfl
    by_cases htn : t < (patch r).nT
    · refine ⟨dart (tau r) (t, l), ih ⟨t, htn, l, hl, rfl⟩, 0, 0, ?_⟩
      rw [dart_old r (t, l) htn]; simp
    have hntQ : (patch (r + 1)).nT = (patch r).nT + (ringOf (patch r).bnd).length := rfl
    obtain ⟨i, rfl⟩ : ∃ i, t = (patch r).nT + i := ⟨t - (patch r).nT, by omega⟩
    have hi : i < (ringOf (patch r).bnd).length := by rw [hntQ] at ht; omega
    have hdart : dart (tau (r + 1)) ((patch r).nT + i, l) =
        tauStep (patch r) (tau r) ((patch r).nT + i) * ga ^ l := by rw [hτ]; rfl
    rw [hdart]
    rcases ring_pos (patch r).bnd i hi with ⟨J, hJ, hJe⟩ | ⟨J, hJ, hk, hJv⟩
    · have hxJ : (ringOf (patch r).bnd)[i]? = some (.E ((patch r).bnd[J]).1 ((patch r).bnd[J]).2.1) := by
        rw [hJe]; exact ringOf_epos _ J hJ
      have hb := bnd_range hPP (List.getElem_mem hJ)
      refine ⟨dart (tau r) (((patch r).bnd[J]).1, ((patch r).bnd[J]).2.1),
        ih ⟨_, hb.1, _, hb.2, rfl⟩, 1, l + 5, ?_⟩
      rw [tauStep_E (patch r) (tau r) i _ _ hxJ]
      have hkey : ga * ga ^ (l + 5) = ga ^ l := by
        rw [← pow_succ', show l + 5 + 1 = l + 6 by omega, pow_add, ga6, mul_one]
      simp only [dart, pow_one, mul_assoc, hkey]
    · have hL0 : 0 < (patch r).bnd.length := by omega
      have hxv : (ringOf (patch r).bnd)[i]? = some .V := by
        have := (ringOf_eposV _ J hJ hk).2
        rw [show epos (patch r).bnd J - 1 = i by omega] at this; exact this
      have hjpL : (J + (patch r).bnd.length - 1) % (patch r).bnd.length < (patch r).bnd.length :=
        Nat.mod_lt _ hL0
      have hjpJ := prev_succ (patch r).bnd.length J hJ
      have hpb := ((prev_of_epos (patch r).bnd J hJ).1 hk).2
      rw [show epos (patch r).bnd J - 1 = i by omega] at hpb
      have hxp := ringOf_epos (patch r).bnd _ hjpL
      rw [← hpb] at hxp
      obtain ⟨hN1, -⟩ := hN _ hjpL
      rw [hjpJ, bAt_eq _ J hJ, bAt_eq _ _ hjpL] at hN1
      have hlegJ := hN1 hk
      have hb := bnd_range hPP (List.getElem_mem hJ)
      refine ⟨dart (tau r) (((patch r).bnd[J]).1, ((patch r).bnd[J]).2.1),
        ih ⟨_, hb.1, _, hb.2, rfl⟩, 2, 5 + l, ?_⟩
      rw [tauStep_V (patch r) (tau r) i hxv, eDart_of hxp]
      simp only [leg, rot, Prod.mk.injEq] at hlegJ
      simp only [dart]
      rw [hlegJ.1, hlegJ.2, ga_pow_mod]
      generalize (patch r).bnd[(J + (patch r).bnd.length - 1) % (patch r).bnd.length] = b
      rw [pow_succ ga b.2.1, pow_add ga 5 l]
      have this' : ∀ X : G64, gs * (ga ^ 5 * (gs * (ga⁻¹ * X))) = ga * ((gs * ga) ^ 2 * (ga ^ 5 * X)) :=
        fun X => by have h := congrArg (· * X) idVt; simpa only [mul_assoc] using h
      simp only [mul_assoc]
      rw [this' (ga ^ l)]

theorem ball_sub_darts (r : ℕ) : Ball64 r ⊆ Darts r := by
  induction r with
  | zero =>
    rintro g ⟨j, rfl⟩
    refine ⟨0, by decide, j % 6, Nat.mod_lt _ (by norm_num), ?_⟩
    simp [dart, tau, ga_pow_mod]
  | succ r ih =>
    rintro g ⟨h, hh, i, j, rfl⟩
    obtain ⟨t, ht, l, hl, rfl⟩ := ih hh
    have hQ : LegsPartition (patch (r + 1)) := legsPartition_all (r + 1)
    have hG := glueOK_all (r + 1)
    obtain ⟨y1, y2, y3, s1, s2, s3, -⟩ := vc r t ht l hl
    have d1 := step_dart hG s1
    have d2 := step_dart hG s2
    have d3 := step_dart hG s3
    have e0 : dart (tau (r + 1)) (t, l) = dart (tau r) (t, l) := dart_old r (t, l) ht
    have hnT : (patch r).nT ≤ (patch (r + 1)).nT := (patch_succ_extends r).2
    -- the four darts at the vertex
    have key : ∃ y : ℕ × ℕ, y.1 < (patch (r + 1)).nT ∧ y.2 < 6 ∧
        dart (tau (r + 1)) y = dart (tau r) (t, l) * (gs * ga) ^ i := by
      rw [← gsa_pow_mod i]
      have h4 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize i % 4 = k at h4 ⊢
      interval_cases k
      · exact ⟨(t, l), by simp only; omega, hl, by rw [e0]; simp⟩
      · exact ⟨y1, (step_range hQ s1).1, (step_range hQ s1).2, by rw [d1, e0, pow_one]⟩
      · exact ⟨y2, (step_range hQ s2).1, (step_range hQ s2).2, by
          rw [d2, d1, e0, pow_two]; simp only [mul_assoc]⟩
      · exact ⟨y3, (step_range hQ s3).1, (step_range hQ s3).2, by
          rw [d3, d2, d1, e0, pow_succ, pow_two]; simp only [mul_assoc]⟩
    obtain ⟨y, hy1, hy2, hy⟩ := key
    refine ⟨y.1, hy1, (y.2 + j) % 6, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [dart_add, ← hy]

/-- **The legs of `patch r` cover exactly the radius-`r` ball of the {6,4} tiling, gluings
    going across sides and leg order going round hexagons** (every radius). -/
theorem patch_covers_ball (r : ℕ) :
    (∀ x y : ℕ × ℕ, Glued (patch r) x y → dart (tau r) y = dart (tau r) x * gs) ∧
    (∀ x : ℕ × ℕ, dart (tau r) (rot x) = dart (tau r) x * ga) ∧
    Darts r = Ball64 r :=
  ⟨fun _ _ h => glued_dart (glueOK_all r) h, fun x => dart_rot _ x,
    Set.Subset.antisymm (darts_sub_ball r) (ball_sub_darts r)⟩

end HappyQEC.Tiling.T1
