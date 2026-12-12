import Borcea.FarPolyDigits
import Borcea.FarPolyTable5

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal5 : eqTest (delta A Y B 5) (key FP5) := by decide +kernel
private theorem sizeA5 : total (delta 1 Y B 5) + cost 1 Y B FP5 < A := by decide +kernel
private theorem sizeY5 : total (delta 1 1 B 5) + cost 1 1 B FP5 < Y := by decide +kernel
private theorem sizeB5 : total (delta 1 1 1 5) + cost 1 1 1 FP5 < B := by decide +kernel
private theorem signs5 : (FP5.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly5 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 5 5).2.1‖ ≤ ‖ce a y b (run 5 5).1‖ :=
  certified equal5 sizeA5 sizeY5 sizeB5 signs5 a y b ha hy

end Borcea.Far.Check
