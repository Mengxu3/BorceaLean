import Borcea.FarPolyDigits
import Borcea.FarPolyTable8

namespace Borcea.Far.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
private theorem equal8 : eqTest (delta A Y B 8) (key FP8) := by decide +kernel
private theorem sizeA8 : total (delta 1 Y B 8) + cost 1 Y B FP8 < A := by decide +kernel
private theorem sizeY8 : total (delta 1 1 B 8) + cost 1 1 B FP8 < Y := by decide +kernel
private theorem sizeB8 : total (delta 1 1 1 8) + cost 1 1 1 FP8 < B := by decide +kernel
private theorem signs8 : (FP8.all fun q => q.all (check 6)) = true := by decide +kernel

theorem poly8 (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run 8 8).2.1‖ ≤ ‖ce a y b (run 8 8).1‖ :=
  certified equal8 sizeA8 sizeY8 sizeB8 signs8 a y b ha hy

end Borcea.Far.Check
