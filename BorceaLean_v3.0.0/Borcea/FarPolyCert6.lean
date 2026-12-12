import Borcea.FarPolyDigits
import Borcea.FarPolyTable6

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal6 : eqTest (delta A Y B 6) (key FP6) := by decide +kernel
private theorem sizeA6 : total (delta 1 Y B 6) + cost 1 Y B FP6 < A := by decide +kernel
private theorem sizeY6 : total (delta 1 1 B 6) + cost 1 1 B FP6 < Y := by decide +kernel
private theorem sizeB6 : total (delta 1 1 1 6) + cost 1 1 1 FP6 < B := by decide +kernel
private theorem signs6 : (FP6.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly6 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 6 6).2.1‖ ≤ ‖ce a y b (run 6 6).1‖ :=
  certified equal6 sizeA6 sizeY6 sizeB6 signs6 a y b ha hy

end Borcea.Far.Check
