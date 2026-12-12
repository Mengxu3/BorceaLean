import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_7_1 : Plan := (.leaf (.leaf 22212547))

theorem h23_7_1 : Box.replay (testDisk 30) 23 7 16 p23_7_1 b23_7_1 = true := by decide +kernel



end Borcea.DataRank.Replay
