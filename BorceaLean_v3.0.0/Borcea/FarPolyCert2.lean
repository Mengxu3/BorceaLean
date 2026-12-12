import Borcea.FarPolyDigits
import Borcea.FarPolyTable2

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal2 : eqTest (delta A Y B 2) (key FP2) := by decide +kernel
private theorem sizeA2 : total (delta 1 Y B 2) + cost 1 Y B FP2 < A := by decide +kernel
private theorem sizeY2 : total (delta 1 1 B 2) + cost 1 1 B FP2 < Y := by decide +kernel
private theorem sizeB2 : total (delta 1 1 1 2) + cost 1 1 1 FP2 < B := by decide +kernel
private theorem signs2 : (FP2.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly2 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 2 2).2.1‖ ≤ ‖ce a y b (run 2 2).1‖ :=
  certified equal2 sizeA2 sizeY2 sizeB2 signs2 a y b ha hy

end Borcea.Far.Check
