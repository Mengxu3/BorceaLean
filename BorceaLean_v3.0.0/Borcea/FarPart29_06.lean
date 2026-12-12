import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_7_15 : Plan := (.split (.split (.leaf (.leaf 511187065)) (.split (.split (.split (.leaf (.leaf 286245732)) (.leaf (.split (.split (.leaf 121956197) (.leaf 483406306)) (.leaf 515402132)))) (.leaf (.leaf 529680199))) (.leaf (.leaf 342012277)))) (.leaf (.leaf 526868255)))

theorem h29_7_15 : Box.replay (testDisk 30) 29 7 22 p29_7_15 b29_7_15 = true := by decide +kernel



end Borcea.DataRank.Replay
