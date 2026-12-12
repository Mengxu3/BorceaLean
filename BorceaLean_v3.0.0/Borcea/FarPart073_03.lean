import Borcea.FarBoxes073
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_3_7 : Plan := (.split (.leaf (.leaf 138047104)) (.split (.split (.split (.split (.leaf (.leaf 25879048)) (.leaf (.leaf 244825265))) (.leaf (.leaf 305623574))) (.split (.split (.split (.split (.leaf (.leaf 9523539)) (.leaf (.leaf 204412638))) (.split (.leaf (.leaf 7422120)) (.leaf (.leaf 130067740)))) (.leaf (.leaf 96425444))) (.leaf (.leaf 265504817)))) (.leaf (.leaf 246235788))))

theorem h7_3_7 : Box.replay (testDisk 30) 7 3 4 p7_3_7 b7_3_7 = true := by decide +kernel



end Borcea.DataRank.Replay
