import Borcea.FarPolyDigits
import Borcea.FarPolyTable4

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal4 : eqTest (delta A Y B 4) (key FP4) := by decide +kernel
private theorem sizeA4 : total (delta 1 Y B 4) + cost 1 Y B FP4 < A := by decide +kernel
private theorem sizeY4 : total (delta 1 1 B 4) + cost 1 1 B FP4 < Y := by decide +kernel
private theorem sizeB4 : total (delta 1 1 1 4) + cost 1 1 1 FP4 < B := by decide +kernel
private theorem signs4 : (FP4.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly4 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 4 4).2.1‖ ≤ ‖ce a y b (run 4 4).1‖ :=
  certified equal4 sizeA4 sizeY4 sizeB4 signs4 a y b ha hy

end Borcea.Far.Check
