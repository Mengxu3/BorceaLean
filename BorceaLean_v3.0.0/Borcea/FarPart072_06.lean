import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_15 : Plan := (.split (.leaf (.leaf 511949030)) (.split (.leaf (.split (.split (.leaf 420502229) (.leaf 538640098)) (.leaf 609922315))) (.leaf (.leaf 615284246))))

theorem h7_2_15 : Box.replay (testDisk 30) 7 2 5 p7_2_15 b7_2_15 = true := by decide +kernel



end Borcea.DataRank.Replay
