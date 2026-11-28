/- RT kernel check, start position 33 (all 41 lengths). One module per row: each row is a
   separate Lean process, which keeps kernel memory under the host RAM guard. -/
import HappyQEC.RT

set_option maxRecDepth 100000

namespace HappyQEC
open HappyQEC.MinCut

theorem rt_row33 : allBelow 41 (fun j => regionOK 33 (j + 1)) = true := by decide +kernel

end HappyQEC
