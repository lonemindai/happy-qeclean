/- `#print axioms` for the version 1.2 headline theorems:
   * `happyRTAllRadii` (lean/HappyQEC/S4/Main.lean), which proves the unedited statement
     `HappyRTAllRadii` (lean/HappyQEC/Tiling/Statement.lean): RT for every radius;
   * `patch_iso_ball` (lean/HappyQEC/Tiling/T1/Inj.lean): `patch r` is the radius-r ball of the
     {6,4} tiling, for every radius r. -/
import HappyQEC.S4.Main
import HappyQEC.Tiling.T1.Inj
open HappyQEC.Tiling HappyQEC.Tiling.T1
-- the theorem's type is exactly the statement in Tiling/Statement.lean
example : HappyRTAllRadii := S4.happyRTAllRadii
#check (S4.happyRTAllRadii : HappyRTAllRadii)
#check @patch_iso_ball
#print axioms HappyQEC.Tiling.S4.happyRTAllRadii
#print axioms HappyQEC.Tiling.T1.patch_iso_ball
-- supporting results
#print axioms HappyQEC.Tiling.S4.peelSplit_all
#print axioms HappyQEC.Tiling.S4.table
#print axioms HappyQEC.Tiling.CutBound.stabEntropyP_le_cutValue
#print axioms HappyQEC.Tiling.CutBound.cut_le_stabEntropyP
#print axioms HappyQEC.Tiling.CutBound.happyRTAllRadii_of_split
#print axioms HappyQEC.Tiling.T1.patch_covers_ball
#print axioms HappyQEC.Tiling.T1.nondegenerate
#print axioms HappyQEC.Tiling.T1.vc
#print axioms HappyQEC.Tiling.T1.connected64
#print axioms HappyQEC.Tiling.T1.simplyConnected64
#print axioms HappyQEC.Tiling.T1.Ball64
#print axioms HappyQEC.Tiling.T1.G64
