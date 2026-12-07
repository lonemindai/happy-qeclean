import HappyQEC
/-! Negative control (bar 4), the refuting direction, on the same region: the kernel proves
    the wrong claim FALSE. -/
open HappyQEC HappyQEC.Boundary HappyQEC.HappyState HappyQEC.VonNeumann HappyQEC.Spectral
open HappyQEC.HappyVN HappyQEC.MinCut

theorem wrong_entropy_region0_false :
    vnEntropy (reducedState_isHermitian (regionOf (interval 0 1)) vecH) ≠
      ((stabEntropy happyGroup (regionOf (interval 0 1)) : ℝ) + 1) * Real.log 2 :=
  happy_vn_off_by_one 0 (by norm_num) 1 (by norm_num) (by norm_num)

#print axioms wrong_entropy_region0_false
