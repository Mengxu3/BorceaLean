import Borcea.FarPolyDigits
import Borcea.FarPolyTable7

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal7 : eqTest (delta A Y B 7) (key FP7) := by decide +kernel
private theorem sizeA7 : total (delta 1 Y B 7) + cost 1 Y B FP7 < A := by decide +kernel
private theorem sizeY7 : total (delta 1 1 B 7) + cost 1 1 B FP7 < Y := by decide +kernel
private theorem sizeB7 : total (delta 1 1 1 7) + cost 1 1 1 FP7 < B := by decide +kernel
private theorem signs7 : (FP7.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly7 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 7 7).2.1‖ ≤ ‖ce a y b (run 7 7).1‖ :=
  certified equal7 sizeA7 sizeY7 sizeB7 signs7 a y b ha hy

end Borcea.Far.Check
