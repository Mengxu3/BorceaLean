import Borcea.FarPolyDigits
import Borcea.FarPolyTable3

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal3 : eqTest (delta A Y B 3) (key FP3) := by decide +kernel
private theorem sizeA3 : total (delta 1 Y B 3) + cost 1 Y B FP3 < A := by decide +kernel
private theorem sizeY3 : total (delta 1 1 B 3) + cost 1 1 B FP3 < Y := by decide +kernel
private theorem sizeB3 : total (delta 1 1 1 3) + cost 1 1 1 FP3 < B := by decide +kernel
private theorem signs3 : (FP3.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly3 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 3 3).2.1‖ ≤ ‖ce a y b (run 3 3).1‖ :=
  certified equal3 sizeA3 sizeY3 sizeB3 signs3 a y b ha hy

end Borcea.Far.Check
