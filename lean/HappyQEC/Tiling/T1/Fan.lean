/-
  HappyQEC/Tiling/T1/Fan.lean — the Lean patch is the {6,4} tiling.

  Local structure of the frozen recipe `patch r`, for every `r`:
  * `nextOK_all`: consecutive boundary legs `b, b'` are related by the vertex between them:
    if one patch tile meets that vertex, `b'` is the next leg of `b`'s tile; if two tiles meet it,
    `b'` is the next leg after crossing the one glued edge there;
  * `vc`: every vertex of every tile of `patch r` is surrounded, in `patch (r+1)`, by a walk that closes
    after four turns (`Fan4`): four tiles meet at every vertex.
-/
import HappyQEC.Tiling.T1.Basic

set_option autoImplicit false

namespace HappyQEC.Tiling.T1
open HappyQEC.Tiling

/-- Boundary leg `j` (with a default outside the range). -/
def bAt (P : Patch) (j : ℕ) : BLeg := P.bnd.getD j (0, 0, 0)

theorem bAt_eq (P : Patch) (j : ℕ) (hj : j < P.bnd.length) : bAt P j = P.bnd[j] := by
  simp [bAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem bAt_of_getElem? {P : Patch} {j : ℕ} {v : BLeg} (h : P.bnd[j]? = some v) : bAt P j = v := by
  simp [bAt, List.getD_eq_getElem?_getD, h]

theorem getElem_of_some {α : Type} {l : List α} {i : ℕ} {v : α} (h : l[i]? = some v) (hi : i < l.length) :
    l[i] = v := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h

/-- Consecutive boundary legs. -/
def NextOK (P : Patch) : Prop := ∀ j, j < P.bnd.length →
  ((bAt P ((j + 1) % P.bnd.length)).2.2 = 1 →
      leg (bAt P ((j + 1) % P.bnd.length)) = rot (leg (bAt P j))) ∧
  ((bAt P ((j + 1) % P.bnd.length)).2.2 ≠ 1 →
      ∃ c, Glued P (rot (leg (bAt P j))) c ∧ leg (bAt P ((j + 1) % P.bnd.length)) = rot c)

theorem nextOK_zero : NextOK (patch 0) := by
  intro j hj
  have h6 : (patch 0).bnd.length = 6 := rfl
  rw [h6] at hj ⊢
  interval_cases j <;> exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem radial_mem_step' (P : Patch) (p : ℕ) (hp : p < (ringOf P.bnd).length) {v : RT}
    (hv : (ringOf P.bnd)[p]? = some v) :
    (P.nT + p, rightLeg v, P.nT + (p + 1) % (ringOf P.bnd).length, 1) ∈ (step P).internal := by
  have h := radial_mem_step P p hp
  rw [getElem_of_some hv hp] at h
  exact h

theorem inward_mem_step' (P : Patch) (p : ℕ) (hp : p < (ringOf P.bnd).length) {t l : ℕ}
    (hv : (ringOf P.bnd)[p]? = some (.E t l)) : (t, l, P.nT + p, 0) ∈ (step P).internal :=
  inward_mem_step P p hp t l (getElem_of_some hv hp)

theorem oc_pos (x : RT) : 0 < oc x := by cases x <;> simp [oc]

theorem oc_le (x : RT) : oc x ≤ 4 := by cases x <;> simp [oc]

theorem step_bnd_len (P : Patch) : (step P).bnd.length = ((ringOf P.bnd).map oc).sum :=
  outerOf_length' P.nT (ringOf P.bnd)

/-- The boundary leg of `step P` at position `off xs i + k`. -/
theorem bAt_step (P : Patch) (i : ℕ) (hi : i < (ringOf P.bnd).length) (k : ℕ)
    (hk : k < oc (ringOf P.bnd)[i]) :
    bAt (step P) (off (ringOf P.bnd) i + k) = (P.nT + i, 2 + k, if k = 0 then 2 else 1) :=
  bAt_of_getElem? (outerOf_getElem_exact P.nT (ringOf P.bnd) i hi k hk)

theorem rightLeg_eq (x : RT) : rightLeg x = (2 + (oc x - 1) + 1) % 6 := by
  cases x <;> rfl

theorem nextOK_step (P : Patch) : NextOK (step P) := by
  intro p hp
  set xs := ringOf P.bnd with hxs
  set m := xs.length with hm
  have hM : (step P).bnd.length = (xs.map oc).sum := step_bnd_len P
  rw [hM] at hp ⊢
  obtain ⟨i, hi, k, hk, rfl⟩ := pos_decomp xs p hp
  have hb := bAt_step P i hi k hk
  rw [hb]
  by_cases hk1 : k + 1 < oc xs[i]
  · -- same tile
    have hlt := off_add_lt xs i hi (k + 1) hk1
    rw [show off xs i + k + 1 = off xs i + (k + 1) by omega, Nat.mod_eq_of_lt hlt,
      bAt_step P i hi (k + 1) hk1]
    have h4 := oc_le xs[i]
    refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
    simp only [leg, rot, Prod.mk.injEq, true_and]
    omega
  · have hkl : k + 1 = oc xs[i] := by omega
    have hsucc := off_succ xs i hi
    have hright : rot (leg (P.nT + i, 2 + k, if k = 0 then 2 else 1)) = (P.nT + i, rightLeg xs[i]) := by
      simp only [leg, rot, rightLeg_eq, Prod.mk.injEq, true_and]
      rw [← hkl]; congr 1
    have hglue : Glued (step P) (P.nT + i, rightLeg xs[i]) (P.nT + (i + 1) % m, 1) :=
      Or.inl (radial_mem_step P i hi)
    by_cases hi1 : i + 1 < m
    · have h0 := oc_pos xs[i + 1]
      have hlt := off_add_lt xs (i + 1) hi1 0 h0
      have hpos : off xs i + k + 1 = off xs (i + 1) + 0 := by omega
      rw [hpos, Nat.mod_eq_of_lt hlt, bAt_step P (i + 1) hi1 0 h0]
      refine ⟨fun h => absurd h (by simp), fun _ => ⟨(P.nT + (i + 1) % m, 1), ?_, ?_⟩⟩
      · rw [hright]; exact hglue
      · simp only [leg, rot, Nat.mod_eq_of_lt hi1]
    · have him : i + 1 = m := by omega
      have hpos : (off xs i + k + 1) % (xs.map oc).sum = off xs 0 + 0 := by
        rw [off_zero, show off xs i + k + 1 = off xs (i + 1) by omega, him, off_length, Nat.mod_self]
      have hm0 : 0 < m := by omega
      have h0 := oc_pos xs[0]
      rw [hpos, bAt_step P 0 hm0 0 h0]
      refine ⟨fun h => absurd h (by simp), fun _ => ⟨(P.nT + (i + 1) % m, 1), ?_, ?_⟩⟩
      · rw [hright]; exact hglue
      · simp only [leg, rot, him, Nat.mod_self]

theorem nextOK_all (r : ℕ) : NextOK (patch r) := by
  cases r with
  | zero => exact nextOK_zero
  | succ r => exact nextOK_step (patch r)

/-- **Boundary vertex closure.** In `patch (r+1)` the walk around the start vertex of every boundary
    leg of `patch r` closes after four turns. -/
theorem bvc (r : ℕ) (j : ℕ) (hj : j < (patch r).bnd.length) :
    Fan4 (patch (r + 1)) (leg (bAt (patch r) j)) := by
  have hN := nextOK_all r
  set P := patch r with hPdef
  have hQ : patch (r + 1) = step P := rfl
  rw [hQ]
  set bs := P.bnd with hbs
  set L := bs.length with hL
  set xs := ringOf bs with hxs
  set m := xs.length with hm
  set n := P.nT with hn
  have hL0 : 0 < L := by omega
  have hmL : m = L + nOnes bs := ringOf_length bs
  set e := epos bs j with he
  have helt : e < m := epos_lt bs j hj
  have hee : xs[e]? = some (.E (bs[j]).1 (bs[j]).2.1) := ringOf_epos bs j hj
  set jp := (j + L - 1) % L with hjp
  have hjpL : jp < L := Nat.mod_lt _ hL0
  have hjpj : (jp + 1) % L = j := prev_succ L j hj
  have hep : xs[epos bs jp]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := ringOf_epos bs jp hjpL
  have heplt : epos bs jp < m := epos_lt bs jp hjpL
  obtain ⟨hN1, hN2⟩ := hN jp hjpL
  rw [hjpj] at hN1 hN2
  rw [bAt_eq P j hj] at hN1 hN2 ⊢
  rw [bAt_eq P jp hjpL] at hN1 hN2
  have hpre := prev_of_epos bs j hj
  -- turn 1: across the inward edge to the edge tile, then leg 1
  have s1 : Step (step P) (leg bs[j]) (n + e, 1) :=
    ⟨(n + e, 0), Or.inl (inward_mem_step' P e helt hee), rfl⟩
  set p0 := (e + m - 1) % m with hp0
  have hp0lt : p0 < m := Nat.mod_lt _ (by omega)
  have hp0e : (p0 + 1) % m = e := prev_succ m e helt
  by_cases hk : (bs[j]).2.2 = 1
  · obtain ⟨hpa, hpb⟩ := hpre.1 hk
    obtain ⟨hV1, hV⟩ := ringOf_eposV bs j hj hk
    have hxv : xs[p0]? = some .V := by rw [hp0, hpa]; exact hV
    have g2 := radial_mem_step' P p0 hp0lt hxv
    rw [hp0e] at g2
    have s2 : Step (step P) (n + e, 1) (n + p0, 1) := ⟨(n + p0, 0), Or.inr g2, rfl⟩
    set p1 := (p0 + m - 1) % m with hp1
    have hp1eq : p1 = epos bs jp := by rw [hp1, hp0, hpa]; exact hpb
    have hp1lt : p1 < m := Nat.mod_lt _ (by omega)
    have hp1p0 : (p1 + 1) % m = p0 := prev_succ m p0 hp0lt
    have hxe : xs[p1]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := by rw [hp1eq]; exact hep
    have g3 := radial_mem_step' P p1 hp1lt hxe
    rw [hp1p0] at g3
    have s3 : Step (step P) (n + p0, 1) (n + p1, 0) := ⟨(n + p1, 5), Or.inr g3, by simp [rot]⟩
    have g4 := inward_mem_step' P p1 hp1lt hxe
    have s4 : Step (step P) (n + p1, 0) (leg bs[j]) :=
      ⟨leg bs[jp], Or.inr g4, (hN1 hk)⟩
    exact ⟨_, _, _, s1, s2, s3, s4⟩
  · have hpa := hpre.2 hk
    have hxe : xs[p0]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := by rw [hp0, hpa]; exact hep
    have g2 := radial_mem_step' P p0 hp0lt hxe
    rw [hp0e] at g2
    have s2 : Step (step P) (n + e, 1) (n + p0, 0) := ⟨(n + p0, 5), Or.inr g2, by simp [rot]⟩
    have g3 := inward_mem_step' P p0 hp0lt hxe
    have s3 : Step (step P) (n + p0, 0) (rot (leg bs[jp])) := ⟨leg bs[jp], Or.inr g3, rfl⟩
    obtain ⟨c, hc, hbc⟩ := hN2 hk
    have s4 : Step (step P) (rot (leg bs[jp])) (leg bs[j]) := ⟨c, glued_step hc, hbc⟩
    exact ⟨_, _, _, s1, s2, s3, s4⟩

theorem bnd_pos (r : ℕ) : 0 < (patch r).bnd.length := by
  induction r with
  | zero => decide
  | succ r ih =>
    show 0 < (step (patch r)).bnd.length
    simp only [step, outerOf_length, nE_ringOf]
    omega

/-- **Vertex closure.** Every vertex of every tile of `patch r` is met by exactly the four tiles of a
    closed walk in `patch (r+1)`: the walk around it closes after four turns. -/
theorem vc (r : ℕ) : ∀ t < (patch r).nT, ∀ l < 6, Fan4 (patch (r + 1)) (t, l) := by
  induction r with
  | zero =>
    intro t ht l hl
    have h1 : (patch 0).nT = 1 := rfl
    have ht0 : t = 0 := by omega
    subst ht0
    have hb := bvc 0 l (by show l < 6; exact hl)
    have hleg : leg (bAt (patch 0) l) = (0, l) := by interval_cases l <;> rfl
    rwa [hleg] at hb
  | succ r ih =>
    intro t ht l hl
    set P := patch r with hPdef
    have hQ : patch (r + 1) = step P := rfl
    have hQ' : patch (r + 1 + 1) = step (patch (r + 1)) := rfl
    have hP' : LegsPartition (patch (r + 1 + 1)) := legsPartition_all (r + 1 + 1)
    set bs := P.bnd with hbs
    set xs := ringOf bs with hxs
    set m := xs.length with hm
    set n := P.nT with hn
    have hPP : LegsPartition P := legsPartition_all r
    have hok := tilesOK_patch r
    -- old tiles: induction hypothesis
    by_cases htn : t < n
    · rw [hQ']; exact fan4_step (ih t htn l hl)
    -- reduction through one turn taken in patch (r+1)
    have red : ∀ {x y : ℕ × ℕ}, Step (patch (r + 1)) x y → Fan4 (patch (r + 1 + 1)) y →
        Fan4 (patch (r + 1 + 1)) x := fun h hy => by
      rw [hQ'] at hy ⊢; rw [← hQ'] at hy ⊢; exact fan4_of_step hP' (by rw [hQ']; exact step_step h) hy
    have hntQ : (patch (r + 1)).nT = n + m := rfl
    -- E tiles, leg 0
    have E0 : ∀ i < m, ∀ tb lb, xs[i]? = some (.E tb lb) → Fan4 (patch (r + 1 + 1)) (n + i, 0) := by
      intro i hi tb lb hx
      have hst : Step (patch (r + 1)) (n + i, 0) (rot (tb, lb)) :=
        ⟨(tb, lb), Or.inr (inward_mem_step' P i hi hx), rfl⟩
      rcases ring_pos bs i hi with ⟨j, hj, rfl⟩ | ⟨j, hj, hk, hij⟩
      · rw [ringOf_epos bs j hj] at hx
        simp only [Option.some.injEq, RT.E.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have hmem : bs[j] ∈ P.bnd := List.getElem_mem hj
        have htb : (bs[j]).1 < n := hok.1 _ hmem
        have hlb := (bnd_range hPP hmem).2
        refine red hst ?_
        rw [hQ']
        exact fan4_step (ih _ htb _ (Nat.mod_lt _ (by norm_num)))
      · have hV := (ringOf_eposV bs j hj hk).2
        rw [show epos bs j - 1 = i by omega, hx] at hV
        simp at hV
    -- V tiles, leg 1
    have V1 : ∀ i < m, xs[i]? = some .V → Fan4 (patch (r + 1 + 1)) (n + i, 1) := by
      intro i hi hx
      rcases ring_pos bs i hi with ⟨j, hj, rfl⟩ | ⟨j, hj, hk, hij⟩
      · rw [ringOf_epos bs j hj] at hx; simp at hx
      · set L := bs.length
        have hL0 : 0 < L := by omega
        set jp := (j + L - 1) % L
        have hjpL : jp < L := Nat.mod_lt _ hL0
        have hpb := ((prev_of_epos bs j hj).1 hk).2
        rw [show epos bs j - 1 = i by omega] at hpb
        have hplt : (i + m - 1) % m < m := Nat.mod_lt _ (by omega)
        have hpi : ((i + m - 1) % m + 1) % m = i := prev_succ m i hi
        have hxe : xs[(i + m - 1) % m]? = some (.E (bs[jp]).1 (bs[jp]).2.1) := by
          rw [hpb]; exact ringOf_epos bs _ hjpL
        have g := radial_mem_step' P _ hplt hxe
        rw [hpi] at g
        exact red (show Step (patch (r + 1)) (n + i, 1) (n + (i + m - 1) % m, 0) from
          ⟨(n + (i + m - 1) % m, 5), Or.inr g, by simp [rot]⟩) (E0 _ hplt _ _ hxe)
    -- E tiles, leg 1
    have E1 : ∀ i < m, ∀ tb lb, xs[i]? = some (.E tb lb) → Fan4 (patch (r + 1 + 1)) (n + i, 1) := by
      intro i hi tb lb _
      set p := (i + m - 1) % m with hp
      have hplt : p < m := Nat.mod_lt _ (by omega)
      have hpi : (p + 1) % m = i := prev_succ m i hi
      have hxp : xs[p]? = some xs[p] := List.getElem?_eq_getElem hplt
      have g := radial_mem_step' P p hplt hxp
      rw [hpi] at g
      cases hv : xs[p] with
      | E t' l' =>
        rw [hv] at hxp g
        exact red (show Step (patch (r + 1)) (n + i, 1) (n + p, 0) from
          ⟨(n + p, 5), Or.inr g, by simp [rot]⟩) (E0 p hplt _ _ hxp)
      | V =>
        rw [hv] at hxp g
        exact red (show Step (patch (r + 1)) (n + i, 1) (n + p, 1) from
          ⟨(n + p, 0), Or.inr g, by simp [rot]⟩) (V1 p hplt hxp)
    -- outer legs: boundary legs of patch (r+1)
    have OUT : ∀ i (hi : i < m), ∀ k < oc xs[i], Fan4 (patch (r + 1 + 1)) (n + i, 2 + k) := by
      intro i hi k hk
      have hb := bAt_step P i hi k hk
      have hlt : off xs i + k < (patch (r + 1)).bnd.length := by
        rw [hQ, step_bnd_len]; exact off_add_lt xs i hi k hk
      have hf := bvc (r + 1) (off xs i + k) hlt
      have hb' : bAt (step P) (off xs i + k) = (n + i, 2 + k, if k = 0 then 2 else 1) := hb
      rw [hQ, hb'] at hf
      exact hf
    -- right radial legs
    have RIGHT : ∀ i (hi : i < m), Fan4 (patch (r + 1 + 1)) (n + i, rightLeg xs[i]) := by
      intro i hi
      have g := radial_mem_step P i hi
      have hi' : (i + 1) % m < m := Nat.mod_lt _ (by omega)
      have h0 := oc_pos xs[(i + 1) % m]
      exact red (show Step (patch (r + 1)) (n + i, rightLeg xs[i]) (n + (i + 1) % m, 2 + 0) from
        ⟨(n + (i + 1) % m, 1), Or.inl g, by simp [rot]⟩) (OUT _ hi' 0 h0)
    -- assemble
    have hi : t - n < m := by rw [hntQ] at ht; omega
    have htt : t = n + (t - n) := by omega
    rw [htt]
    set i := t - n
    have hxi : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    cases hv : xs[i] with
    | E tb lb =>
      rw [hv] at hxi
      have hr := RIGHT i hi
      have ho := OUT i hi
      rw [hv] at hr ho
      simp only [oc, rightLeg] at hr ho
      interval_cases l
      · exact E0 i hi tb lb hxi
      · exact E1 i hi tb lb hxi
      · exact ho 0 (by norm_num)
      · exact ho 1 (by norm_num)
      · exact ho 2 (by norm_num)
      · exact hr
    | V =>
      rw [hv] at hxi
      have hr := RIGHT i hi
      have ho := OUT i hi
      rw [hv] at hr ho
      simp only [oc, rightLeg] at hr ho
      interval_cases l
      · exact hr
      · exact V1 i hi hxi
      · exact ho 0 (by norm_num)
      · exact ho 1 (by norm_num)
      · exact ho 2 (by norm_num)
      · exact ho 3 (by norm_num)

end HappyQEC.Tiling.T1
