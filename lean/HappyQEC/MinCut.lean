/-
  HappyQEC/MinCut.lean — the min-cut side of RT for the 13-tensor hexagon network.

  Ported verbatim (namespace changes only) from the the first-round development
  (Happy/RT.lean lines 38-231 and the loop helpers of Happy/Perfect.lean). QECLean has no
  graph / min-cut theory, so nothing here duplicates it. `IsMinCut A c` quantifies over all
  2^13 tile partitions; the lower bound is a theorem (edge-disjoint walks ⇒ cut edges,
  `paths_le_cut`), and `cutCertOK_sound` turns a checked certificate into `IsMinCut`.
-/
import HappyQEC.Data

namespace HappyQEC.MinCut
open HappyQEC.Data

/-! ## Finite loops (`Nat.rec`-style so the kernel evaluates them fast) -/

/-- `allBelow n p = true` iff `p i = true` for every `i < n`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => p i && ih) n

theorem allBelow_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ k ih =>
    show (p k && allBelow k p) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · exact h ▸ h1
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- `sumBelow n f = f 0 + … + f (n-1)` over the integers. -/
def sumBelow (n : Nat) (f : Nat → Int) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun i ih => f i + ih) n

/-- number of 1-bits among the lowest `n` bits of `x` (the size of a leg set). -/
def popc (n x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => (x >>> j) % 2 + ih) n

-- `List.rec` has no code generator; these definitions are only ever evaluated by the kernel.
noncomputable section

/-! ## Kernel-friendly list helpers -/

/-- `nth l d i` = `l[i]` or `d` if out of range (written with `List.rec` for kernel speed). -/
def nth {α : Type} (l : List α) (d : α) (i : Nat) : α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun a _ ih i => if i == 0 then a else ih (i - 1)) l i

/-! ## The network as a graph with two terminals -/

/-- Terminal nodes: `13` = source (region side), `14` = sink (complement side). -/
def SRC : Nat := 13
def SNK : Nat := 14

/-- Endpoints of edge `e` for boundary region `A` (bitmask over the 42 boundary legs):
    `e < 18`: internal edge between two tiles; `18 ≤ e < 60`: boundary leg `b = e - 18`,
    joining its tile to `SRC` if `b ∈ A`, else to `SNK`. -/
def endpoints (A e : Nat) : Nat × Nat :=
  if e < 18 then ((nth internal (0, 0, 0, 0) e).1, (nth internal (0, 0, 0, 0) e).2.2.1)
  else ((nth boundary (0, 0) (e - 18)).1, if A.testBit (e - 18) then 13 else 14)

/-- side of node `v` under the tile set `m` (bitmask over the 13 tiles): source side iff
    `v = SRC` or `v` is a tile in `m`. The sink is never on the source side. -/
def side (m v : Nat) : Bool := v == 13 || (decide (v < 13) && m.testBit v)

/-- edge `e` is cut by the partition `m` -/
def crosses (A m e : Nat) : Bool := side m (endpoints A e).1 != side m (endpoints A e).2

/-- number of legs cut by the tile partition `m` -/
def cut (A m : Nat) : Nat := ((List.range 60).filter (crosses A m)).length

/-- `c` is the minimum cut for region `A`: every one of the 2^13 tile partitions cuts at least
    `c` legs, and some partition cuts exactly `c`. -/
def IsMinCut (A c : Nat) : Prop :=
  (∀ m < 2 ^ 13, c ≤ cut A m) ∧ ∃ m < 2 ^ 13, cut A m = c

/-! ## Lower bound: edge-disjoint source–sink walks force cut edges (proved) -/

/-- `walkOK A es u`: the edge list `es` is a walk in the graph from node `u` to `SNK`. -/
def walkOK (A : Nat) (es : List Nat) (u : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun u => u == 14)
    (fun e _ ih u => decide (e < 60) &&
      (if u == (endpoints A e).1 then ih (endpoints A e).2
       else if u == (endpoints A e).2 then ih (endpoints A e).1 else false)) es u

def good (A m e : Nat) : Bool := decide (e < 60) && crosses A m e

theorem walk_cross (A m : Nat) : ∀ (es : List Nat) (u : Nat),
    walkOK A es u = true → side m u = true → ∃ e ∈ es, good A m e = true := by
  intro es
  induction es with
  | nil =>
    intro u h hs
    have hu : u = 14 := by simpa [walkOK] using h
    subst hu
    simp [side] at hs
  | cons e r ih =>
    intro u h hs
    have h' : (decide (e < 60) &&
      (if u == (endpoints A e).1 then walkOK A r (endpoints A e).2
       else if u == (endpoints A e).2 then walkOK A r (endpoints A e).1 else false)) = true := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨he, h2⟩ := h'
    by_cases h1 : (u == (endpoints A e).1) = true
    · rw [if_pos h1] at h2
      have hu : u = (endpoints A e).1 := by simpa using h1
      by_cases hs2 : side m (endpoints A e).2 = true
      · obtain ⟨e', he', hg⟩ := ih _ h2 hs2
        exact ⟨e', List.mem_cons_of_mem _ he', hg⟩
      · refine ⟨e, List.mem_cons_self .., ?_⟩
        simp only [good, crosses, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨he, ?_⟩
        rw [← hu, hs]; simpa using hs2
    · rw [if_neg h1] at h2
      by_cases h3 : (u == (endpoints A e).2) = true
      · rw [if_pos h3] at h2
        have hu : u = (endpoints A e).2 := by simpa using h3
        by_cases hs1 : side m (endpoints A e).1 = true
        · obtain ⟨e', he', hg⟩ := ih _ h2 hs1
          exact ⟨e', List.mem_cons_of_mem _ he', hg⟩
        · refine ⟨e, List.mem_cons_self .., ?_⟩
          simp only [good, crosses, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨he, ?_⟩
          rw [← hu, hs]; simpa using hs1
      · rw [if_neg h3] at h2
        exact absurd h2 (by simp)

/-- the first cut edge on a walk -/
def pick (A m : Nat) (es : List Nat) : Nat := (es.find? (good A m)).getD 0

theorem pick_spec (A m : Nat) (es : List Nat) (h : ∃ e ∈ es, good A m e = true) :
    pick A m es ∈ es ∧ good A m (pick A m es) = true := by
  have hs : (es.find? (good A m)).isSome := List.find?_isSome.mpr h
  cases hf : es.find? (good A m) with
  | none => rw [hf] at hs; exact absurd hs (by simp)
  | some a =>
    simp only [pick, hf, Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem nodup_map_of_flatten (f : List Nat → Nat) : ∀ P : List (List Nat),
    (∀ p ∈ P, f p ∈ p) → P.flatten.Nodup → (P.map f).Nodup
  | [], _, _ => List.nodup_nil
  | p :: P, hf, hd => by
    rw [List.flatten_cons, List.nodup_append] at hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_flatten f P (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hd.2.1⟩
    intro hmem
    obtain ⟨q, hq, hfq⟩ := List.mem_map.mp hmem
    exact hd.2.2 (f p) (hf p (List.mem_cons_self ..)) (f q)
      (List.mem_flatten.mpr ⟨q, hq, hf q (List.mem_cons_of_mem _ hq)⟩) hfq.symm

/-- **Max-flow ≤ min-cut, the direction we need**: if `P` is a list of walks from `SRC` to
    `SNK` using pairwise distinct edges, then every tile partition cuts at least `|P|` legs. -/
theorem paths_le_cut (A m : Nat) (P : List (List Nat))
    (hw : ∀ p ∈ P, walkOK A p 13 = true) (hd : P.flatten.Nodup) : P.length ≤ cut A m := by
  have hspec : ∀ p ∈ P, pick A m p ∈ p ∧ good A m (pick A m p) = true := fun p hp =>
    pick_spec A m p (walk_cross A m p 13 (hw p hp) (by simp [side]))
  have hnd : (P.map (pick A m)).Nodup :=
    nodup_map_of_flatten (pick A m) P (fun p hp => (hspec p hp).1) hd
  have hsub : P.map (pick A m) ⊆ (List.range 60).filter (crosses A m) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hg := (hspec p hp).2
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hg.1, hg.2⟩
  have := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_map] at this
  exact this

/-! ## Checking certificates -/

/-- `distinctB l acc`: no element of `l` repeats, and none is already a set bit of `acc`. -/
def distinctB (l : List Nat) (acc : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ ih acc => !acc.testBit e && ih (acc ||| (1 <<< e))) l acc

theorem distinctB_sound : ∀ (l : List Nat) (acc : Nat), distinctB l acc = true →
    l.Nodup ∧ ∀ e ∈ l, acc.testBit e = false := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨List.nodup_nil, by simp⟩
  | cons e r ih =>
    intro acc h
    have h' : (!acc.testBit e && distinctB r (acc ||| (1 <<< e))) = true := h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h'
    obtain ⟨h1, h2⟩ := ih _ h'.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, ?_⟩
    · have := h2 e hm
      simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at this
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h'.1
      · have := h2 x hx
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

def allPathsOK (A : Nat) (P : List (List Nat)) : Bool :=
  List.rec true (fun p _ ih => walkOK A p 13 && ih) P

theorem allPathsOK_sound (A : Nat) : ∀ P : List (List Nat), allPathsOK A P = true →
    ∀ p ∈ P, walkOK A p 13 = true := by
  intro P
  induction P with
  | nil => intro _ p hp; simp at hp
  | cons q P ih =>
    intro h p hp
    have h' : (walkOK A q 13 && allPathsOK A P) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h'.1
    · exact ih h'.2 p hp

/-- decode a packed path list (base 64, low digit first, 63 = separator, d = edge d-1).
    Its correctness is irrelevant to soundness: whatever it returns is checked. -/
def decode (pk : Nat) : List (List Nat) :=
  (Nat.rec (motive := fun _ => Nat → List Nat → List (List Nat) → List (List Nat))
    (fun _ cur acc => (cur.reverse :: acc).reverse)
    (fun _ ih pk cur acc =>
      if pk == 0 then (cur.reverse :: acc).reverse
      else if pk % 64 == 63 then ih (pk / 64) [] (cur.reverse :: acc)
      else ih (pk / 64) ((pk % 64 - 1) :: cur) acc) 128) pk [] []

/-- the certificate `(m, pk)` proves that `c` is the min cut of region `A` -/
def cutCertOK (A c m pk : Nat) : Bool :=
  decide (m < 2 ^ 13) && cut A m == c && (decode pk).length == c &&
    allPathsOK A (decode pk) && distinctB (decode pk).flatten 0

theorem cutCertOK_sound (A c m pk : Nat) (h : cutCertOK A c m pk = true) : IsMinCut A c := by
  simp only [cutCertOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hm, hcut⟩, hlen⟩, hpaths⟩, hdist⟩ := h
  refine ⟨fun m' _ => ?_, ⟨m, hm, hcut⟩⟩
  rw [← hlen]
  exact paths_le_cut A m' (decode pk) (allPathsOK_sound A _ hpaths)
    (distinctB_sound _ 0 hdist).1


/-- the contiguous region of `len` boundary legs starting at leg `s` (cyclically) -/
def interval (s len : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => ih ||| (1 <<< ((s + j) % 42))) len

/-- certificate for region (s, len) -/
def certFor (s len : Nat) : Nat × Nat := nth (nth certs [] s) (0, 0) (len - 1)

end
end HappyQEC.MinCut
