import Borcea.FarPolyDigits
import Borcea.FarPolyTable1

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal1 : eqTest (delta A Y B 1) (key FP1) := by decide +kernel
private theorem sizeA1 : total (delta 1 Y B 1) + cost 1 Y B FP1 < A := by decide +kernel
private theorem sizeY1 : total (delta 1 1 B 1) + cost 1 1 B FP1 < Y := by decide +kernel
private theorem sizeB1 : total (delta 1 1 1 1) + cost 1 1 1 FP1 < B := by decide +kernel
private theorem signs1 : (FP1.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly1 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 1 1).2.1‖ ≤ ‖ce a y b (run 1 1).1‖ :=
  certified equal1 sizeA1 sizeY1 sizeB1 signs1 a y b ha hy

end Borcea.Far.Check
