import Borcea.FarPolyCert1
import Borcea.FarPolyCert2
import Borcea.FarPolyCert3
import Borcea.FarPolyCert4
import Borcea.FarPolyCert5
import Borcea.FarPolyCert6
import Borcea.FarPolyCert7
import Borcea.FarPolyCert8

namespace Borcea.Far.Check
theorem proved {k : ℕ} (hp : 1 ≤ k) (hu : k ≤ 8)
    (a y b : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run k k).2.1‖ ≤ ‖ce a y b (run k k).1‖ := by
  interval_cases k
  · exact poly1 a y b ha hy
  · exact poly2 a y b ha hy
  · exact poly3 a y b ha hy
  · exact poly4 a y b ha hy
  · exact poly5 a y b ha hy
  · exact poly6 a y b ha hy
  · exact poly7 a y b ha hy
  · exact poly8 a y b ha hy

end Borcea.Far.Check
