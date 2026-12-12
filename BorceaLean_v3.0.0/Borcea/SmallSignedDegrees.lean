import Borcea.SmallRun
import Borcea.Checks04
import Borcea.Checks05

namespace Borcea
open Seven

theorem degree_five_through_six {m : ℕ} (hl : 4 ≤ m) (hu : m ≤ 5) : Residual m → False := by
  apply SmallRun.degree_of_runs hl hu
  interval_cases m
  · exact fun hi hj => SmallRun.checked4 hi hj
  · exact fun hi hj => SmallRun.checked5 hi hj

end Borcea
