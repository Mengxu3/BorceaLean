import Borcea.ThroughSeven
import Borcea.MidDegrees
import Borcea.HighDegrees
import Borcea.FromThirtyTwo

/-! The degree parameter m counts the other roots. -/
namespace Borcea

theorem Residual.impossible {m : ℕ} (r : Residual m) : False := by
  have hm := residual_degree_le_thirty r
  by_cases h : m ≤ 6
  · exact Residual.exclude_through_seven h r
  by_cases h : m ≤ 14
  · exact degree_eight_through_15 (by omega) h r
  exact degree_sixteen_through_31 (by omega) hm r

end Borcea
