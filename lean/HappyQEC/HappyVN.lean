/-
  HappyQEC/HappyVN.lean — gap 3a(i) closed for the HaPPY network (bar 3), and the negative
  control (bar 4).

  * `happy_rt_vonNeumann`: for each of the 1722 contiguous boundary regions `A`
    (`A = interval s len`, `s < 42`, `0 < len < 42`), the von Neumann entropy of the reduced
    state `ρ_A = tr_{Aᶜ} |ψ_H⟩⟨ψ_H| / ⟨ψ_H|ψ_H⟩` of the contracted HaPPY state equals
    `stabEntropy happyGroup A · ln 2`, and `stabEntropy happyGroup A` is the minimum cut of `A`.
  * `happy_rt_vonNeumann_mincut`: the same, as "`S_vN(ρ_A) = c · ln 2` for the min-cut value
    `c`".
  * `happy_vn_off_by_one`: **negative control.** For every contiguous region, the claim
    `S_vN(ρ_A) = (stabEntropy happyGroup A + 1) · ln 2` (one bit too many) is false, as a
    kernel-checked theorem.
-/
import HappyQEC.VonNeumann
import HappyQEC.Pure

namespace HappyQEC.HappyVN

open Quantum Quantum.StabilizerGroup HappyQEC HappyQEC.Boundary HappyQEC.HappyState
open HappyQEC.VonNeumann HappyQEC.Spectral HappyQEC.StabProjector HappyQEC.MinCut

/-- **RT with true von Neumann entropy, HaPPY network (bar 3).** `vecH` is the contracted
    13-tile state `ψ_H` (as a vector on the 42 boundary qubits). For every contiguous boundary
    region `A`, `S_vN(tr_{Aᶜ} |ψ_H⟩⟨ψ_H| / ⟨ψ_H|ψ_H⟩) = stabEntropy happyGroup A · ln 2`, and
    `stabEntropy happyGroup A` is the minimum cut of `A`. -/
theorem happy_rt_vonNeumann :
    ∀ s < 42, ∀ len, 0 < len → len < 42 →
      vnEntropy (reducedState_isHermitian (regionOf (interval s len)) vecH) =
          (stabEntropy happyGroup (regionOf (interval s len)) : ℝ) * Real.log 2 ∧
        IsMinCut (interval s len) (stabEntropy happyGroup (regionOf (interval s len))) := by
  intro s hs len h0 h42
  exact ⟨vnEntropy_reducedState happyGroup Pure.card_elems_happyGroup vecH_mem_codespace
      vecH_ne_zero _,
    happy_rt_contracted.2.2.2.2.2 s hs len h0 h42⟩

/-- **The same, as `S_vN(ρ_A) = mincut(A) · ln 2`.** -/
theorem happy_rt_vonNeumann_mincut :
    ∀ s < 42, ∀ len, 0 < len → len < 42 →
      ∃ c : ℕ, IsMinCut (interval s len) c ∧
        vnEntropy (reducedState_isHermitian (regionOf (interval s len)) vecH) =
          (c : ℝ) * Real.log 2 := by
  intro s hs len h0 h42
  obtain ⟨h1, h2⟩ := happy_rt_vonNeumann s hs len h0 h42
  exact ⟨_, h2, h1⟩

/-- The min-cut value of a region is unique, so the entropy pins it down. -/
theorem isMinCut_unique {A c c' : ℕ} (h : IsMinCut A c) (h' : IsMinCut A c') : c = c' := by
  obtain ⟨h1, m, hm, hmc⟩ := h
  obtain ⟨h1', m', hm', hmc'⟩ := h'
  have := h1 m' hm'
  have := h1' m hm
  omega

/-- **Negative control (bar 4).** On every contiguous region, the wrong-entropy claim
    "`S_vN(ρ_A)` is one bit more than `stabEntropy`" is refuted by the kernel. -/
theorem happy_vn_off_by_one :
    ∀ s < 42, ∀ len, 0 < len → len < 42 →
      vnEntropy (reducedState_isHermitian (regionOf (interval s len)) vecH) ≠
        ((stabEntropy happyGroup (regionOf (interval s len)) : ℝ) + 1) * Real.log 2 := by
  intro s hs len h0 h42 h
  rw [(happy_rt_vonNeumann s hs len h0 h42).1] at h
  have hl : Real.log 2 = 0 := by linear_combination -h
  exact (Real.log_pos one_lt_two).ne' hl

/-- Negative control, min-cut form: no value other than the min cut gives the entropy. -/
theorem happy_vn_wrong_cut :
    ∀ s < 42, ∀ len, 0 < len → len < 42 → ∀ c : ℕ, IsMinCut (interval s len) c →
      ∀ c' : ℕ, c' ≠ c →
        vnEntropy (reducedState_isHermitian (regionOf (interval s len)) vecH) ≠
          (c' : ℝ) * Real.log 2 := by
  intro s hs len h0 h42 c hc c' hne h
  obtain ⟨h1, h2⟩ := happy_rt_vonNeumann s hs len h0 h42
  rw [h1] at h
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h3 : (stabEntropy happyGroup (regionOf (interval s len)) : ℝ) = c' :=
    mul_right_cancel₀ hl h
  have h4 : stabEntropy happyGroup (regionOf (interval s len)) = c' := by exact_mod_cast h3
  exact hne (h4.symm.trans (isMinCut_unique h2 hc))

end HappyQEC.HappyVN
