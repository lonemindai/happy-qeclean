/-
  HappyQEC/RTAll.lean — **headline: exact RT for every contiguous boundary region.**

  For each of the 42 × 41 = 1722 contiguous regions `A` of the 42-qubit boundary of the
  13-tensor hexagon HaPPY network, the stabilizer entanglement entropy of `A` in the boundary
  state (`presentation.toCode`, a QECLean `[[42, 0]]` stabilizer code) equals the minimum
  number of legs cut by any of the 2^13 tile partitions separating `A` from its complement.
-/
import HappyQEC.RTRows.R00
import HappyQEC.RTRows.R01
import HappyQEC.RTRows.R02
import HappyQEC.RTRows.R03
import HappyQEC.RTRows.R04
import HappyQEC.RTRows.R05
import HappyQEC.RTRows.R06
import HappyQEC.RTRows.R07
import HappyQEC.RTRows.R08
import HappyQEC.RTRows.R09
import HappyQEC.RTRows.R10
import HappyQEC.RTRows.R11
import HappyQEC.RTRows.R12
import HappyQEC.RTRows.R13
import HappyQEC.RTRows.R14
import HappyQEC.RTRows.R15
import HappyQEC.RTRows.R16
import HappyQEC.RTRows.R17
import HappyQEC.RTRows.R18
import HappyQEC.RTRows.R19
import HappyQEC.RTRows.R20
import HappyQEC.RTRows.R21
import HappyQEC.RTRows.R22
import HappyQEC.RTRows.R23
import HappyQEC.RTRows.R24
import HappyQEC.RTRows.R25
import HappyQEC.RTRows.R26
import HappyQEC.RTRows.R27
import HappyQEC.RTRows.R28
import HappyQEC.RTRows.R29
import HappyQEC.RTRows.R30
import HappyQEC.RTRows.R31
import HappyQEC.RTRows.R32
import HappyQEC.RTRows.R33
import HappyQEC.RTRows.R34
import HappyQEC.RTRows.R35
import HappyQEC.RTRows.R36
import HappyQEC.RTRows.R37
import HappyQEC.RTRows.R38
import HappyQEC.RTRows.R39
import HappyQEC.RTRows.R40
import HappyQEC.RTRows.R41

namespace HappyQEC
open HappyQEC.MinCut

theorem rt_rows : ∀ s < 42, allBelow 41 (fun j => regionOK s (j + 1)) = true := by
  intro s hs
  interval_cases s
  exacts [rt_row0, rt_row1, rt_row2, rt_row3, rt_row4, rt_row5, rt_row6, rt_row7, rt_row8, rt_row9, rt_row10, rt_row11, rt_row12, rt_row13, rt_row14, rt_row15, rt_row16, rt_row17, rt_row18, rt_row19, rt_row20, rt_row21, rt_row22, rt_row23, rt_row24, rt_row25, rt_row26, rt_row27, rt_row28, rt_row29, rt_row30, rt_row31, rt_row32, rt_row33, rt_row34, rt_row35, rt_row36, rt_row37, rt_row38, rt_row39, rt_row40, rt_row41]

/-- **Exact Ryu–Takayanagi, all contiguous regions.** -/
theorem rt_all_contiguous :
    ∀ s < 42, ∀ len, 0 < len → len < 42 →
      IsMinCut (interval s len)
        (stabEntropy presentation.toCode.toStabilizerGroup (regionOf (interval s len))) := by
  intro s hs len h0 h42
  apply regionOK_sound
  have h := (allBelow_iff _ _).1 (rt_rows s hs) (len - 1) (by omega)
  rwa [Nat.sub_add_cancel h0] at h

end HappyQEC
