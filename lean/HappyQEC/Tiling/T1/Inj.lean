/-
  HappyQEC/Tiling/T1/Inj.lean — the Lean patch is the {6,4} tiling.

  **Injectivity, and the isomorphism `patch r ≅ ball r` for every `r`.**

  The legs of all the patches together (tile ids are stable from one radius to the next) carry
  an action of the tiling group `G64`: `a` turns a leg to the next leg of its tile, `s` sends a
  leg to the leg it is glued to (every leg is glued once the next layer is added).  The three
  relations hold: `a⁶` and `s²` trivially, `(s a)⁴` because every vertex closes after four turns
  (`vc`, HappyQEC/Tiling/T1/Fan.lean).  Acting on the central leg `(0,0)` undoes `dart (tau r)`: so two different
  legs never go to the same dart.
-/
import HappyQEC.Tiling.T1.Cover

set_option autoImplicit false

namespace HappyQEC.Tiling.T1
open HappyQEC.Tiling

/-! ## Every leg is glued one layer later -/

theorem nT_gt (r : ℕ) : r < (patch r).nT := by
  induction r with
  | zero => decide
  | succ r ih =>
    show r + 1 < (step (patch r)).nT
    have h := bnd_pos r
    simp only [step, ringOf_length]
    omega

theorem glued_next (r : ℕ) {x : ℕ × ℕ} (h1 : x.1 < (patch r).nT) (h2 : x.2 < 6) :
    ∃ y, Glued (patch (r + 1)) x y := by
  have hPP : LegsPartition (patch r) := legsPartition_all r
  rcases bnd_or_glued hPP h1 h2 with ⟨b, hb, hbx⟩ | ⟨y, hy⟩
  · obtain ⟨J, hJ, rfl⟩ := List.mem_iff_getElem.mp hb
    have he := epos_getElem (patch r).bnd J hJ
    have hm := inward_mem_step (patch r) (epos (patch r).bnd J) (epos_lt _ J hJ) _ _ he
    refine ⟨((patch r).nT + epos (patch r).bnd J, 0), Or.inl ?_⟩
    rw [← hbx]; exact hm
  · exact ⟨y, glued_succ hy⟩

/-! ## The partner of a leg -/

open Classical in
/-- The leg glued to `x` (once the layer after `x`'s tile is added). -/
noncomputable def partner (x : ℕ × ℕ) : ℕ × ℕ :=
  if h : ∃ y, Glued (patch (x.1 + 1)) x y then Classical.choose h else x

theorem partner_spec {x : ℕ × ℕ} (h2 : x.2 < 6) : Glued (patch (x.1 + 1)) x (partner x) := by
  have h : ∃ y, Glued (patch (x.1 + 1)) x y :=
    glued_next x.1 (lt_of_lt_of_le (Nat.lt_succ_self x.1) (Nat.succ_le_of_lt (nT_gt x.1))) h2
  unfold partner
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem nT_mono {r r' : ℕ} (h : r ≤ r') : (patch r).nT ≤ (patch r').nT := by
  induction r', h using Nat.le_induction with
  | base => exact le_refl _
  | succ r' _ ih => exact le_trans ih (patch_succ_extends r').2

theorem partner_eq {r : ℕ} {x y : ℕ × ℕ} (h : Glued (patch r) x y) : partner x = y := by
  have hx2 := (glued_range (legsPartition_all r) h).1.2
  have hs := partner_spec hx2
  have hR := legsPartition_all (max r (x.1 + 1))
  exact glued_unique hR (glued_le (le_max_right _ _) hs) (glued_le (le_max_left _ _) h)

theorem partner_lt {x : ℕ × ℕ} (h2 : x.2 < 6) : (partner x).2 < 6 :=
  (glued_range (legsPartition_all _) (partner_spec h2)).2.2

theorem partner_partner {x : ℕ × ℕ} (h2 : x.2 < 6) : partner (partner x) = x :=
  partner_eq (partner_spec h2).symm

/-! ## The action of `G64` on legs -/

def rotF (x : ℕ × ℕ) : ℕ × ℕ := if x.2 < 6 then (x.1, (x.2 + 1) % 6) else x
def rotB (x : ℕ × ℕ) : ℕ × ℕ := if x.2 < 6 then (x.1, (x.2 + 5) % 6) else x

theorem rotB_rotF (x : ℕ × ℕ) : rotB (rotF x) = x := by
  obtain ⟨t, l⟩ := x
  by_cases h : l < 6
  · have h' : (l + 1) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    simp only [rotF, rotB, if_pos h, if_pos h', Prod.mk.injEq, true_and]; omega
  · simp [rotF, rotB, h]

theorem rotF_rotB (x : ℕ × ℕ) : rotF (rotB x) = x := by
  obtain ⟨t, l⟩ := x
  by_cases h : l < 6
  · have h' : (l + 5) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    simp only [rotF, rotB, if_pos h, if_pos h', Prod.mk.injEq, true_and]; omega
  · simp [rotF, rotB, h]

/-- `a` on legs: the next leg of the same tile. -/
def Arot : Equiv.Perm (ℕ × ℕ) := ⟨rotF, rotB, rotB_rotF, rotF_rotB⟩

open Classical in
/-- `s` on legs: the glued leg. -/
noncomputable def sF (x : ℕ × ℕ) : ℕ × ℕ := if x.2 < 6 then partner x else x

theorem sF_inv : Function.Involutive sF := by
  intro x
  by_cases h : x.2 < 6
  · have h' := partner_lt h
    simp only [sF, if_pos h, if_pos h', partner_partner h]
  · simp only [sF, if_neg h]

noncomputable def Sp : Equiv.Perm (ℕ × ℕ) := Function.Involutive.toPerm sF sF_inv

theorem Sp_apply (x : ℕ × ℕ) : Sp x = sF x := rfl
theorem Arot_apply (x : ℕ × ℕ) : Arot x = rotF x := rfl

theorem rotF_iter6 (x : ℕ × ℕ) : rotF (rotF (rotF (rotF (rotF (rotF x))))) = x := by
  obtain ⟨t, l⟩ := x
  by_cases h : l < 6
  · interval_cases l <;> simp [rotF]
  · simp [rotF, h]

theorem Arot6 : Arot ^ 6 = 1 := by
  ext x : 1
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Arot_apply, Equiv.Perm.one_apply]
  exact rotF_iter6 x

theorem Sp2 : Sp ^ 2 = 1 := by
  ext x : 1
  simp only [pow_two, Equiv.Perm.mul_apply, Sp_apply, sF_inv x, Equiv.Perm.one_apply]

theorem AS_step {r : ℕ} {u v : ℕ × ℕ} (h : Step (patch r) u v) : (Arot * Sp) u = v := by
  obtain ⟨z, hz, rfl⟩ := h
  have hu := (glued_range (legsPartition_all r) hz).1.2
  have hz2 := (glued_range (legsPartition_all r) hz).2.2
  simp only [Equiv.Perm.mul_apply, Sp_apply, sF, if_pos hu, partner_eq hz, Arot_apply, rotF,
    if_pos hz2, rot]

theorem AS4 : (Arot * Sp) ^ 4 = 1 := by
  ext x : 1
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases h : x.2 < 6
  · obtain ⟨y1, y2, y3, s1, s2, s3, s4⟩ := vc x.1 x.1 (nT_gt x.1) x.2 h
    have e1 := AS_step s1
    have e2 := AS_step s2
    have e3 := AS_step s3
    have e4 := AS_step s4
    simp only [Equiv.Perm.mul_apply] at e1 e2 e3 e4
    rw [show ((x.1, x.2) : ℕ × ℕ) = x from rfl] at e1
    rw [e1, e2, e3, e4]
  · simp [Sp_apply, sF, h, Arot_apply, rotF]

/-- The generators' images, as a right action through the opposite group. -/
noncomputable def gimg : Fin 2 → (Equiv.Perm (ℕ × ℕ))ᵐᵒᵖ := ![MulOpposite.op Arot, MulOpposite.op Sp]

theorem gimg_rels : ∀ r ∈ rels64, FreeGroup.lift gimg r = 1 := by
  intro r hr
  simp only [rels64, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of]
    show MulOpposite.op Arot ^ 6 = 1
    rw [← MulOpposite.op_pow, Arot6, MulOpposite.op_one]
  · simp only [map_pow, FreeGroup.lift_apply_of]
    show MulOpposite.op Sp ^ 2 = 1
    rw [← MulOpposite.op_pow, Sp2, MulOpposite.op_one]
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    show (MulOpposite.op Sp * MulOpposite.op Arot) ^ 4 = 1
    rw [← MulOpposite.op_mul, ← MulOpposite.op_pow, AS4, MulOpposite.op_one]

noncomputable def rho : G64 →* (Equiv.Perm (ℕ × ℕ))ᵐᵒᵖ := PresentedGroup.toGroup gimg_rels

/-- The right action of `G64` on legs. -/
noncomputable def act (x : ℕ × ℕ) (g : G64) : ℕ × ℕ := (rho g).unop x

theorem act_one (x : ℕ × ℕ) : act x 1 = x := by
  simp [act, map_one]

theorem act_mul (x : ℕ × ℕ) (g h : G64) : act x (g * h) = act (act x g) h := by
  simp only [act, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

theorem act_ga (x : ℕ × ℕ) : act x ga = rotF x := by
  have h : rho ga = MulOpposite.op Arot := PresentedGroup.toGroup.of gimg_rels (x := 0)
  simp only [act, h, MulOpposite.unop_op, Arot_apply]

theorem act_gs (x : ℕ × ℕ) : act x gs = sF x := by
  have h : rho gs = MulOpposite.op Sp := PresentedGroup.toGroup.of gimg_rels (x := 1)
  simp only [act, h, MulOpposite.unop_op, Sp_apply]

theorem act_ga_pow (t l j : ℕ) (hl : l < 6) : act (t, l) (ga ^ j) = (t, (l + j) % 6) := by
  induction j with
  | zero => rw [pow_zero, act_one, Nat.add_zero, Nat.mod_eq_of_lt hl]
  | succ j ih =>
    have h6 : (l + j) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rw [pow_succ, act_mul, ih, act_ga, rotF, if_pos h6]
    simp only [Prod.mk.injEq, true_and]; omega

theorem act_partner {r : ℕ} {x y : ℕ × ℕ} (h : Glued (patch r) x y) : act x gs = y := by
  have hx2 := (glued_range (legsPartition_all r) h).1.2
  rw [act_gs, sF, if_pos hx2, partner_eq h]

/-! ## The action undoes the map -/

theorem act_tau (r : ℕ) : ∀ t < (patch r).nT, act (0, 0) (tau r t) = (t, 0) := by
  induction r with
  | zero =>
    intro t ht
    have h1 : (patch 0).nT = 1 := rfl
    have : t = 0 := by omega
    subst this
    exact act_one _
  | succ r ih =>
    intro t ht
    have hPP : LegsPartition (patch r) := legsPartition_all r
    have hτ : tau (r + 1) = tauStep (patch r) (tau r) := rfl
    by_cases htn : t < (patch r).nT
    · rw [tau_old r t htn]; exact ih t htn
    have hntQ : (patch (r + 1)).nT = (patch r).nT + (ringOf (patch r).bnd).length := rfl
    obtain ⟨i, rfl⟩ : ∃ i, t = (patch r).nT + i := ⟨t - (patch r).nT, by omega⟩
    have hi : i < (ringOf (patch r).bnd).length := by rw [hntQ] at ht; omega
    rw [hτ]
    -- an edge tile at ring position `p` glued to boundary leg `bs[J]`
    have hE : ∀ p J, ∀ hJ : J < (patch r).bnd.length, p = epos (patch r).bnd J →
        act (0, 0) (tau r ((patch r).bnd[J]).1 * ga ^ ((patch r).bnd[J]).2.1 * gs) =
          ((patch r).nT + p, 0) := by
      intro p J hJ hp
      have hb := bnd_range hPP (List.getElem_mem hJ)
      have he := epos_getElem (patch r).bnd J hJ
      have hm := inward_mem_step (patch r) (epos (patch r).bnd J) (epos_lt _ J hJ) _ _ he
      rw [act_mul, act_mul, ih _ hb.1, act_ga_pow _ _ _ (by norm_num), Nat.zero_add,
        Nat.mod_eq_of_lt hb.2, hp]
      exact act_partner (r := r + 1) (Or.inl hm)
    rcases ring_pos (patch r).bnd i hi with ⟨J, hJ, hJe⟩ | ⟨J, hJ, hk, hJv⟩
    · have hxJ : (ringOf (patch r).bnd)[i]? =
          some (.E ((patch r).bnd[J]).1 ((patch r).bnd[J]).2.1) := by
        rw [hJe]; exact ringOf_epos _ J hJ
      rw [tauStep_E (patch r) (tau r) i _ _ hxJ]
      exact hE i J hJ hJe
    · have hL0 : 0 < (patch r).bnd.length := by omega
      have hxv : (ringOf (patch r).bnd)[i]? = some .V := by
        have := (ringOf_eposV _ J hJ hk).2
        rw [show epos (patch r).bnd J - 1 = i by omega] at this; exact this
      have hjpL : (J + (patch r).bnd.length - 1) % (patch r).bnd.length < (patch r).bnd.length :=
        Nat.mod_lt _ hL0
      have hpb := ((prev_of_epos (patch r).bnd J hJ).1 hk).2
      rw [show epos (patch r).bnd J - 1 = i by omega] at hpb
      have hxp := ringOf_epos (patch r).bnd _ hjpL
      rw [← hpb] at hxp
      rw [tauStep_V (patch r) (tau r) i hxv, eDart_of hxp]
      set m := (ringOf (patch r).bnd).length with hm
      set p := (i + m - 1) % m with hp
      have hplt : p < m := Nat.mod_lt _ (by omega)
      have hpi : (p + 1) % m = i := prev_succ m i hi
      have hrad := radial_mem_step' (patch r) p hplt hxp
      rw [hpi] at hrad
      rw [act_mul, act_mul, act_mul, hE p _ hjpL hpb, act_ga_pow _ _ _ (by norm_num)]
      simp only [Nat.zero_add, rightLeg, Nat.reduceMod] at hrad ⊢
      rw [act_partner (r := r + 1) (x := ((patch r).nT + p, 5)) (y := ((patch r).nT + i, 1)) (Or.inl hrad), ← ga5, act_ga_pow _ _ _ (by norm_num)]

/-- **Left inverse.** Acting on the central leg undoes `dart (tau r)`. -/
theorem act_dart (r : ℕ) {x : ℕ × ℕ} (h1 : x.1 < (patch r).nT) (h2 : x.2 < 6) :
    act (0, 0) (dart (tau r) x) = x := by
  rw [dart, act_mul, act_tau r x.1 h1, act_ga_pow _ _ _ (by norm_num), Nat.zero_add,
    Nat.mod_eq_of_lt h2]

/-! ## The isomorphism -/

/-- `x` is a leg of `patch r`. -/
def IsLeg (r : ℕ) (x : ℕ × ℕ) : Prop := x.1 < (patch r).nT ∧ x.2 < 6

theorem dart_inj (r : ℕ) {x y : ℕ × ℕ} (hx : IsLeg r x) (hy : IsLeg r y)
    (h : dart (tau r) x = dart (tau r) y) : x = y := by
  rw [← act_dart r hx.1 hx.2, ← act_dart r hy.1 hy.2, h]

/-- A boundary leg's dart has its across-the-side neighbour outside the ball. -/
theorem bnd_out (r : ℕ) {b : BLeg} (hb : b ∈ (patch r).bnd) :
    dart (tau r) (leg b) * gs ∉ Ball64 r := by
  intro hin
  rw [← (patch_covers_ball r).2.2] at hin
  obtain ⟨t, ht, l, hl, he⟩ := hin
  obtain ⟨J, hJ, rfl⟩ := List.mem_iff_getElem.mp hb
  have hrange := bnd_range (legsPartition_all r) (List.getElem_mem hJ)
  have he' := congrArg (act (0, 0)) he
  rw [act_mul, act_dart r hrange.1 hrange.2, act_dart r ht hl] at he'
  have hepos := epos_getElem (patch r).bnd J hJ
  have hm := inward_mem_step (patch r) (epos (patch r).bnd J) (epos_lt _ J hJ) _ _ hepos
  have hg : Glued (patch (r + 1)) (leg (patch r).bnd[J]) ((patch r).nT + epos (patch r).bnd J, 0) :=
    Or.inl hm
  rw [act_partner hg] at he'
  simp only [Prod.mk.injEq] at he'
  omega

/-- **T1 (every radius).** The map `dart (tau r)` from the legs of `patch r` to the darts of the
    {6,4} tiling `G64` is an isomorphism onto the radius-`r` ball:
    1. it is injective;
    2. its image is exactly `Ball64 r`;
    3. it keeps leg order: the next leg counter-clockwise goes to the next side of the hexagon;
    4. two legs are glued in `patch r` exactly when their darts are across one side;
    5. a boundary leg of `patch r` goes to a dart whose neighbour across the side is outside the
       ball (and every non-boundary leg is glued, so its neighbour is inside). -/
theorem patch_iso_ball (r : ℕ) :
    (∀ x y, IsLeg r x → IsLeg r y → dart (tau r) x = dart (tau r) y → x = y) ∧
    {g | ∃ x, IsLeg r x ∧ g = dart (tau r) x} = Ball64 r ∧
    (∀ x, IsLeg r x → dart (tau r) (rot x) = dart (tau r) x * ga ∧ IsLeg r (rot x)) ∧
    (∀ x y, IsLeg r x → IsLeg r y → (Glued (patch r) x y ↔ dart (tau r) y = dart (tau r) x * gs)) ∧
    (∀ b ∈ (patch r).bnd, IsLeg r (leg b) ∧ dart (tau r) (leg b) * gs ∉ Ball64 r) ∧
    (∀ x, IsLeg r x → (∃ b ∈ (patch r).bnd, leg b = x) ∨ ∃ y, IsLeg r y ∧ Glued (patch r) x y) := by
  have hPP := legsPartition_all r
  obtain ⟨hglue, hrot, hball⟩ := patch_covers_ball r
  refine ⟨fun x y hx hy h => dart_inj r hx hy h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hball]
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx.1, x.2, hx.2, rfl⟩
    · rintro ⟨t, ht, l, hl, rfl⟩; exact ⟨(t, l), ⟨ht, hl⟩, rfl⟩
  · intro x hx
    exact ⟨hrot x, hx.1, Nat.mod_lt _ (by norm_num)⟩
  · intro x y hx hy
    constructor
    · exact hglue x y
    · intro h
      rcases bnd_or_glued hPP hx.1 hx.2 with ⟨b, hb, hbx⟩ | ⟨z, hz⟩
      · exfalso
        apply bnd_out r hb
        rw [hbx, ← h, ← hball]
        exact ⟨y.1, hy.1, y.2, hy.2, rfl⟩
      · have hzr := (glued_range hPP hz).2
        have := hglue x z hz
        rw [← h] at this
        rw [dart_inj r ⟨hzr.1, hzr.2⟩ hy this] at hz
        exact hz
  · intro b hb
    exact ⟨bnd_range hPP hb, bnd_out r hb⟩
  · intro x hx
    rcases bnd_or_glued hPP hx.1 hx.2 with h | ⟨y, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, (glued_range hPP hy).2, hy⟩

end HappyQEC.Tiling.T1
