/-
  HappyQEC/S4/Main.lean — HaPPY RT for every radius, stages S4 and S6.

  * `step_split`: the induction step (see Step.lean's header for the argument);
  * `full_peel`: from the whole boundary, every tile of `patch r` is peelable;
  * `peelSplit_all`: **S4** — for every radius `r` and every contiguous region `A`,
    `PeelSplit r A`;
  * `happyRTAllRadii`: **the frozen statement `HappyRTAllRadii`**, by `happyRTAllRadii_of_split`.
-/
import HappyQEC.S4.Step

set_option autoImplicit false

namespace HappyQEC.Tiling
namespace S4

open CutBound

section main

variable (P : Patch)

/-- Middle outer leg of the edge tile of old leg `b`. -/
def gmid (b : ℕ) : ℕ := off (ringOf P.bnd) (epos P.bnd b) + 1

theorem ocAt_epos (b : ℕ) (hb : b < P.bnd.length) : ocAt P (epos P.bnd b) = 3 := by
  rw [ocAt_eq P _ (epos_lt _ _ hb), epos_getElem _ _ hb] <;> rfl

theorem gmid_lt (b : ℕ) (hb : b < P.bnd.length) : gmid P b < (step P).bnd.length := by
  unfold gmid
  rw [step_bnd_length]
  exact off_add_lt _ _ (epos_lt _ _ hb) 1 (by rw [epos_getElem _ _ hb]; simp [oc])

theorem gmid_gap (b b' : ℕ) (h : b < b') (hb' : b' < P.bnd.length) : gmid P b + 3 ≤ gmid P b' := by
  unfold gmid
  have h1 := epos_strictMono P.bnd h hb'
  have h2 := off_succ' P (epos P.bnd b) (epos_lt _ _ (by omega))
  rw [ocAt_epos P b (by omega)] at h2
  have h3 := off_mono (ringOf P.bnd) (show epos P.bnd b + 1 ≤ epos P.bnd b' by omega)
    (le_of_lt (epos_lt _ _ hb'))
  omega

theorem mem_ringOf_E {bs : List BLeg} {t l : ℕ} (h : RT.E t l ∈ ringOf bs) :
    ∃ k, (t, l, k) ∈ bs := by
  induction bs with
  | nil => simp [ringOf] at h
  | cons x bs ih =>
    rw [ringOf_cons, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨t', l', k'⟩ := x
      refine ⟨k', ?_⟩
      split_ifs at h <;> simp_all
    · obtain ⟨k, hk⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk⟩

theorem compl_inArc (n s len p : ℕ) (hs : s < n) (hl : len < n) (hp : p < n) :
    InArc n ((s + len) % n) (n - len) p ↔ ¬ InArc n s len p := by
  have h1 := mem_contiguous_iff n ((s + len) % n) (n - len) (Nat.mod_lt (s + len) (by omega)) ⟨p, hp⟩
  rw [← compl_contiguous n s len hs hl, Finset.mem_compl, mem_contiguous_iff n s len hs] at h1
  exact h1.symm

/-- **The induction step.** -/
theorem step_split (hok : ∀ x ∈ P.bnd, x.1 < P.nT) (hm : 3 ≤ P.bnd.length)
    (hn : 12 ≤ (step P).bnd.length)
    (IH : ∀ s len, s < P.bnd.length → 0 < len → len < P.bnd.length →
      Split P (contiguous _ s len))
    (hfull : ∃ M, Peelable P Finset.univ M ∧ ∀ t < P.nT, t ∈ M)
    (s len : ℕ) (hs : s < (step P).bnd.length) (h0 : 0 < len) (hl : len < (step P).bnd.length)
    (hbig : (step P).bnd.length ≤ 2 * len) :
    Split (step P) (contiguous _ s len) := by
  set n := (step P).bnd.length with hndef
  set m := P.bnd.length with hmdef
  set N := (ringOf P.bnd).length with hNdef
  set A := contiguous n s len with hA
  have hN : 3 ≤ N := by have := n_le_4N P; omega
  have hN0 : 0 < N := by omega
  have facts := tile_facts P s len hs h0 hl hn
  have hRr := peel_ringSet P A
  have hBb := peel_ringSet P Aᶜ
  have hgeR := ringSet_ge P A
  have hgeB := ringSet_ge P Aᶜ
  obtain ⟨Mf, hMf, hMfc⟩ := hfull
  -- every ring tile is a V tile (4 outer legs) or an E tile (3)
  have hkind : ∀ j < N, ocAt P j = 4 ∨ ocAt P j = 3 := by
    intro j hj; rw [ocAt_eq P j hj]
    rcases getD_cases P j hj with he | ⟨t, l, he⟩ <;> rw [he] <;> simp [oc]
  -- edge tiles of old legs
  have hE : ∀ b < m, epos P.bnd b < N ∧ ocAt P (epos P.bnd b) = 3 :=
    fun b hb => ⟨epos_lt _ _ hb, ocAt_epos P b hb⟩
  -- cover of old tiles and ring tiles, as a template
  have cover_of : ∀ (M W : Finset ℕ), (∀ t < P.nT, t ∈ M ∨ t ∈ W) →
      (∀ j < N, P.nT + j ∈ M ∨ P.nT + j ∈ W) → ∀ t < (step P).nT, t ∈ M ∨ t ∈ W := by
    intro M W ho hr t ht
    rw [step_nT] at ht
    rcases Nat.lt_or_ge t P.nT with h | h
    · exact ho t h
    · have := hr (t - P.nT) (by omega)
      rwa [show P.nT + (t - P.nT) = t by omega] at this
  have hbigA : 6 ≤ len := by omega
  rcases Nat.lt_or_ge (n - len) 5 with hsmall | hlarge
  · ----------------------------------------------------------------- small complement
    have hlen8 : 8 ≤ len := by omega
    -- D = old legs whose edge tile has its middle leg outside A; it has at most two elements
    have three : ∀ x y z, x < m → y < m → z < m → x ≠ y → x ≠ z → y ≠ z →
        ¬ InArc n s len (gmid P x) → ¬ InArc n s len (gmid P y) → ¬ InArc n s len (gmid P z) →
        False := by
      intro x y z hx hy hz hxy hxz hyz h1 h2 h3
      have gx := gmid_lt P x hx; have gy := gmid_lt P y hy; have gz := gmid_lt P z hz
      have g1 : x < y → gmid P x + 3 ≤ gmid P y := fun h => gmid_gap P x y h hy
      have g2 : y < x → gmid P y + 3 ≤ gmid P x := fun h => gmid_gap P y x h hx
      have g3 : x < z → gmid P x + 3 ≤ gmid P z := fun h => gmid_gap P x z h hz
      have g4 : z < x → gmid P z + 3 ≤ gmid P x := fun h => gmid_gap P z x h hx
      have g5 : y < z → gmid P y + 3 ≤ gmid P z := fun h => gmid_gap P y z h hz
      have g6 : z < y → gmid P z + 3 ≤ gmid P y := fun h => gmid_gap P z y h hy
      unfold InArc at h1 h2 h3
      omega
    -- the old tiles: a set peelable from the legs whose edge tile is A-coloured, covering all
    obtain ⟨C, Mold, hMold, hC, hcov⟩ : ∃ (C : Finset (Fin m)) (Mold : Finset ℕ),
        Peelable P C Mold ∧ (∀ b ∈ C, InArc n s len (gmid P b)) ∧ ∀ t < P.nT, t ∈ Mold := by
      have hs2 : (s + len) % n < n := Nat.mod_lt _ (by omega)
      rcases preimage_arc m n ((s + len) % n) (n - len) hs2 (by omega) (gmid P)
        (fun b b' h hb' => by have := gmid_gap P b b' h hb'; omega)
        (fun b hb => gmid_lt P b hb) with hD | hD | ⟨s', len', hs', hl0', hl', hD⟩
      · -- no old leg in D: C = everything
        refine ⟨Finset.univ, Mf, hMf, fun b _ => ?_, hMfc⟩
        have := hD b b.2
        rwa [compl_inArc n s len _ hs hl (gmid_lt P b b.2), not_not] at this
      · -- every old leg in D: impossible
        exfalso
        have e := fun b (hb : b < m) =>
          (compl_inArc n s len _ hs hl (gmid_lt P b hb)).mp (hD b hb)
        exact three 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (e 0 (by omega)) (e 1 (by omega)) (e 2 (by omega))
      · -- D is an arc of at most two legs
        have hlen' : len' ≤ 2 := by
          by_contra hc
          have e := fun b (hb : b < m) (hin : InArc m s' len' b) =>
            (compl_inArc n s len _ hs hl (gmid_lt P b hb)).mp ((hD b hb).mpr hin)
          let f : ℕ → ℕ := fun i => if s' + i < m then s' + i else s' + i - m
          have hf : ∀ i < 3, f i < m ∧ InArc m s' len' (f i) := by
            intro i hi; simp only [f, InArc]; split_ifs <;> omega
          refine three (f 0) (f 1) (f 2) (hf 0 (by omega)).1 (hf 1 (by omega)).1
            (hf 2 (by omega)).1 ?_ ?_ ?_ (e _ (hf 0 (by omega)).1 (hf 0 (by omega)).2)
            (e _ (hf 1 (by omega)).1 (hf 1 (by omega)).2)
            (e _ (hf 2 (by omega)).1 (hf 2 (by omega)).2) <;>
          (simp only [f]; split_ifs <;> omega)
        obtain ⟨MD, WD, hMD, hWD, hcD⟩ := IH s' len' hs' hl0' hl'
        have hcard : (contiguous m s' len').card ≤ 2 := by
          calc (contiguous m s' len').card
              ≤ ((Finset.range len').image fun i => (⟨(s' + i) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)).card := by
                apply Finset.card_le_card
                intro b hb
                rw [mem_contiguous_iff m s' len' hs'] at hb
                rw [Finset.mem_image]
                have hbm := b.2
                unfold InArc at hb
                rcases hb with hb | hb
                · refine ⟨b - s', by rw [Finset.mem_range]; omega, Fin.ext ?_⟩
                  show (s' + (↑b - s')) % m = ↑b
                  rw [show s' + (↑b - s') = ↑b by omega, Nat.mod_eq_of_lt hbm]
                · refine ⟨b + m - s', by rw [Finset.mem_range]; omega, Fin.ext ?_⟩
                  show (s' + (↑b + m - s')) % m = ↑b
                  rw [show s' + (↑b + m - s') = ↑b + m by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hbm]
            _ ≤ (Finset.range len').card := Finset.card_image_le
            _ ≤ 2 := by rw [Finset.card_range]; omega
        have hMD0 := Peelable.eq_empty_of_card_le_two hcard hMD
        subst hMD0
        refine ⟨(contiguous m s' len')ᶜ, WD, hWD, fun b hb => ?_, fun t ht => ?_⟩
        · rw [Finset.mem_compl, mem_contiguous_iff m s' len' hs'] at hb
          have := mt (hD b b.2).mp hb
          rwa [compl_inArc n s len _ hs hl (gmid_lt P b b.2), not_not] at this
        · rcases hcD t ht with h | h
          · simp at h
          · exact h
    -- the A side: ring set, then old tiles, then late edge tiles
    have hM1 : Peelable (step P) A (ringSet P A ∪ Mold) :=
      lift P hMold hRr hgeR (fun b hb => mem_SR P A _ (hE b b.2).1
        ((facts _ (hE b b.2).1).2.1 (hE b b.2).2 (hC b hb) (by omega)))
    let Late : Finset ℕ := ((Finset.range N).filter fun j => ocAt P j = 3 ∧ 1 ≤ cX P A j ∧
      (3 ≤ cX P A (pv P j) ∨ 3 ≤ cX P A (nx P j))).image (P.nT + ·)
    have hM2 : Peelable (step P) A ((ringSet P A ∪ Mold) ∪ Late) := by
      refine Peelable.batch hM1 Late ?_
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjN, h3, h1, hnb⟩ := hj
      refine ⟨by rw [step_nT]; omega, ?_⟩
      rcases getD_cases P j hjN with he | ⟨t, l, he⟩
      · rw [ocAt_eq P j hjN, he] at h3; simp [oc] at h3
      · have hr := rc_ringE P A (ringSet P A ∪ Mold) j hjN t l he
        have hcx : cX P A j = cntO P A j 3 := by
          have h3' : ocAt P j = 3 := h3
          unfold cX; rw [h3']
        have ht' : t < P.nT := by
          obtain ⟨k, hk⟩ := mem_ringOf_E (he ▸ List.getElem_mem hjN)
          exact hok _ hk
        have i3 : ind (t ∈ ringSet P A ∪ Mold) = 1 :=
          ind_one (Finset.mem_union_right _ (hcov t ht'))
        have hS1 : ∀ i < N, 3 ≤ cX P A i → ind (P.nT + i ∈ ringSet P A ∪ Mold) = 1 :=
          fun i hi h => ind_one (Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_S1 P A i hi h)))
        have hpv : pv P j < N := Nat.mod_lt _ hN0
        have hnx : nx P j < N := Nat.mod_lt _ hN0
        unfold pv nx at hnb
        unfold pv at hpv
        unfold nx at hnx
        rcases hnb with h | h
        · have := hS1 _ hpv h; omega
        · have := hS1 _ hnx h; omega
    refine ⟨_, _, hM2, hBb, cover_of _ _ (fun t ht => Or.inl (Finset.mem_union_left _
      (Finset.mem_union_right _ (hcov t ht)))) ?_⟩
    intro j hj
    obtain ⟨fV, fR, -, fL⟩ := facts j hj
    rcases hkind j hj with h4 | h3
    · rcases fV h4 with h | h
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_SR P A j hj h)))
      · exact Or.inr (mem_SR P Aᶜ j hj h)
    · by_cases hmid : InArc n s len (off (ringOf P.bnd) j + 1)
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_SR P A j hj (fR h3 hmid (by omega)))))
      · rcases fL h3 hmid (by omega) with h | ⟨h1, h2⟩
        · exact Or.inr (mem_SR P Aᶜ j hj h)
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by
            simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hj, h3, h1, h2⟩, rfl⟩))
  · ----------------------------------------------------------------- large complement
    -- ring tiles are coloured
    have hring : ∀ j < N, P.nT + j ∈ ringSet P A ∨ P.nT + j ∈ ringSet P Aᶜ := by
      intro j hj
      obtain ⟨fV, fR, fB, -⟩ := facts j hj
      rcases hkind j hj with h4 | h3
      · rcases fV h4 with h | h
        · exact Or.inl (mem_SR P A j hj h)
        · exact Or.inr (mem_SR P Aᶜ j hj h)
      · by_cases hmid : InArc n s len (off (ringOf P.bnd) j + 1)
        · exact Or.inl (mem_SR P A j hj (fR h3 hmid (by omega)))
        · exact Or.inr (mem_SR P Aᶜ j hj (fB h3 hmid hlarge))
    have hredE : ∀ b < m, InArc n s len (gmid P b) → P.nT + epos P.bnd b ∈ ringSet P A :=
      fun b hb h => mem_SR P A _ (hE b hb).1 ((facts _ (hE b hb).1).2.1 (hE b hb).2 h (by omega))
    have hblueE : ∀ b < m, ¬ InArc n s len (gmid P b) → P.nT + epos P.bnd b ∈ ringSet P Aᶜ :=
      fun b hb h => mem_SR P Aᶜ _ (hE b hb).1 ((facts _ (hE b hb).1).2.2.1 (hE b hb).2 h hlarge)
    rcases preimage_arc m n s len hs hl (gmid P)
      (fun b b' h hb' => by have := gmid_gap P b b' h hb'; omega)
      (fun b hb => gmid_lt P b hb) with hC | hC | ⟨s', len', hs', hl0', hl', hC⟩
    · -- every edge tile Aᶜ-coloured
      have hW := lift P hMf hBb hgeB (fun b _ => hblueE b b.2 (hC b b.2))
      exact ⟨_, _, hRr, hW, cover_of _ _ (fun t ht => Or.inr (Finset.mem_union_right _ (hMfc t ht)))
        (fun j hj => (hring j hj).imp id (Finset.mem_union_left _))⟩
    · -- every edge tile A-coloured
      have hM := lift P hMf hRr hgeR (fun b _ => hredE b b.2 (hC b b.2))
      exact ⟨_, _, hM, hBb, cover_of _ _ (fun t ht => Or.inl (Finset.mem_union_right _ (hMfc t ht)))
        (fun j hj => (hring j hj).imp (Finset.mem_union_left _) id)⟩
    · -- C an arc: lift its split on both sides
      obtain ⟨M', W', hM', hW', hc'⟩ := IH s' len' hs' hl0' hl'
      have hM := lift P hM' hRr hgeR (fun b hb => hredE b b.2
        ((hC b b.2).mpr ((mem_contiguous_iff m s' len' hs' b).mp hb)))
      have hW := lift P hW' hBb hgeB (fun b hb => hblueE b b.2 (by
        rw [Finset.mem_compl, mem_contiguous_iff m s' len' hs'] at hb
        exact mt (hC b b.2).mp hb))
      exact ⟨_, _, hM, hW, cover_of _ _ (fun t ht => (hc' t ht).imp (Finset.mem_union_right _)
        (Finset.mem_union_right _))
        (fun j hj => (hring j hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _))⟩

/-- From the whole boundary, every tile is peelable (one layer). -/
theorem full_step (hfull : ∃ M, Peelable P Finset.univ M ∧ ∀ t < P.nT, t ∈ M) :
    ∃ M, Peelable (step P) Finset.univ M ∧ ∀ t < (step P).nT, t ∈ M := by
  obtain ⟨Mf, hMf, hMfc⟩ := hfull
  have hall : ∀ j < (ringOf P.bnd).length, 3 ≤ cX P Finset.univ j := by
    intro j hj
    have hoff : off (ringOf P.bnd) j + ocAt P j ≤ (step P).bnd.length := by
      rw [← off_succ' P j hj]; exact off_le_n P (j + 1) (by omega)
    have : cX P Finset.univ j = ocAt P j := by
      unfold cX cntO
      rw [List.countP_eq_length.mpr, List.length_range]
      intro k hk
      rw [List.mem_range] at hk
      simp only [decide_eq_true_eq]
      exact ⟨by omega, Finset.mem_univ _⟩
    rw [this]; exact oc_ge _
  have hR := peel_ringSet P Finset.univ
  have hM := lift P hMf hR (ringSet_ge P _) (fun b _ => by
    unfold ringSet
    exact Finset.mem_union_left _ (mem_S1 P _ _ (epos_lt _ _ b.2) (hall _ (epos_lt _ _ b.2))))
  refine ⟨_, hM, fun t ht => ?_⟩
  rw [step_nT] at ht
  rcases Nat.lt_or_ge t P.nT with h | h
  · exact Finset.mem_union_right _ (hMfc t h)
  · apply Finset.mem_union_left
    unfold ringSet
    apply Finset.mem_union_left
    have := mem_S1 P Finset.univ (t - P.nT) (by omega) (hall _ (by omega))
    rwa [show P.nT + (t - P.nT) = t by omega] at this

end main

theorem full_peel (r : ℕ) :
    ∃ M, Peelable (patch r) Finset.univ M ∧ ∀ t < (patch r).nT, t ∈ M := by
  induction r with
  | zero =>
    refine ⟨{0}, ?_, fun t ht => ?_⟩
    · have := Peelable.add (P := patch 0) (A := Finset.univ) Peelable.empty
        (Finset.notMem_empty 0) (by decide) (by decide)
      simpa using this
    · have : t = 0 := by simp [patch, centre] at ht; omega
      simp [this]
  | succ r ih => exact full_step (patch r) ih

theorem bLen_ge (r : ℕ) : 6 ≤ bLen r := by
  induction r with
  | zero => decide
  | succ r ih => simp only [bLen, counts] at ih ⊢; omega

theorem bLen_succ_ge (r : ℕ) : 18 ≤ bLen (r + 1) := by
  have := bLen_ge r
  simp only [bLen, counts] at this ⊢; omega

/-- **S4.** For every radius and every contiguous boundary region, the tiles split into a set
    peelable from the region and a set peelable from its complement. -/
theorem split_all (r : ℕ) : ∀ s len, s < (patch r).bnd.length → 0 < len →
    len < (patch r).bnd.length → Split (patch r) (contiguous _ s len) := by
  induction r with
  | zero => exact fun s len hs h0 hl => peelSplit_zero s hs len hl h0
  | succ r ih =>
    intro s len hs h0 hl
    have hm : 3 ≤ (patch r).bnd.length := by have := (patch_counts r).1; have := bLen_ge r; omega
    have hn18 : 18 ≤ (step (patch r)).bnd.length := by
      have h1 := (patch_counts (r + 1)).1
      have h2 := bLen_succ_ge r
      show 18 ≤ (patch (r + 1)).bnd.length
      omega
    have key := step_split (patch r) (tilesOK_patch r).1 hm (by omega) ih (full_peel r)
    change s < (step (patch r)).bnd.length at hs
    change len < (step (patch r)).bnd.length at hl
    show Split (step (patch r)) (contiguous (step (patch r)).bnd.length s len)
    rcases Nat.lt_or_ge ((step (patch r)).bnd.length) (2 * len + 1) with hb | hb
    · exact key s len hs h0 hl (by omega)
    · have hs2 : (s + len) % (step (patch r)).bnd.length < (step (patch r)).bnd.length :=
        Nat.mod_lt _ (by omega)
      have h := key ((s + len) % (step (patch r)).bnd.length) ((step (patch r)).bnd.length - len)
        hs2 (by omega) (by omega) (by omega)
      rw [← compl_contiguous _ s len hs hl] at h
      have := Split.compl h
      rwa [compl_compl] at this

theorem peelSplit_all : ∀ r s len, s < (patch r).bnd.length → 0 < len →
    len < (patch r).bnd.length → PeelSplit r (contiguous _ s len) :=
  fun r => split_all r

/-- **THE FROZEN STATEMENT, PROVED.** For every radius `r` and every contiguous boundary region `A`
    of the radius-`r` HaPPY hexagon patch, the stabilizer entropy of the contracted boundary state
    on `A` equals the minimum cut of `A`. -/
theorem happyRTAllRadii : HappyRTAllRadii := happyRTAllRadii_of_split peelSplit_all

end S4
end HappyQEC.Tiling
