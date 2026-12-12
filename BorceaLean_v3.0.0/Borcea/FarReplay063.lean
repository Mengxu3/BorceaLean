import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def plan6_3 : Plan :=
  (.split (.leaf (.leaf 140250334)) (.split (.split (.leaf (.leaf 55394040)) (.split (.split (.split (.leaf (.leaf 55434732)) (.split (.leaf (.leaf 26333109)) (.leaf (.leaf 149537632)))) (.leaf (.leaf 127642511))) (.leaf (.leaf 199586204)))) (.leaf (.leaf 194239206))))

theorem ok6_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 6 3 (6-3) plan = true := by
  refine ⟨plan6_3, ?_⟩
  decide +kernel

end Borcea.Far.Replay
