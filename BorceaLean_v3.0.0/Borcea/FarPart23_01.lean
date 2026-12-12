import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_4_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 375755808) (.leaf 525116823)) (.leaf 569607991))) (.leaf (.split (.leaf 470729209) (.leaf 617423657)))) (.leaf (.leaf 515641864))) (.split (.leaf (.leaf 443470316)) (.leaf (.leaf 403014425)))) (.split (.leaf (.leaf 516322784)) (.leaf (.leaf 510842422))))

theorem h23_4_3 : Box.replay (testDisk 30) 23 4 19 p23_4_3 b23_4_3 = true := by decide +kernel


def p23_5_8 : Plan := (.leaf (.leaf 344797863))

theorem h23_5_8 : Box.replay (testDisk 30) 23 5 18 p23_5_8 b23_5_8 = true := by decide +kernel

def p23_5_72 : Plan := (.leaf (.leaf 491229272))

theorem h23_5_72 : Box.replay (testDisk 30) 23 5 18 p23_5_72 b23_5_72 = true := by decide +kernel

def p23_5_146 : Plan := (.split (.split (.leaf (.split (.leaf 465708987) (.leaf 542885526))) (.split (.split (.split (.leaf (.split (.split (.leaf 426459521) (.leaf 514245840)) (.leaf 549060646))) (.leaf (.split (.split (.leaf 420915514) (.leaf 516039820)) (.leaf 553937448)))) (.leaf (.split (.split (.split (.leaf 375313088) (.leaf 488377536)) (.leaf 508991734)) (.leaf 546548288)))) (.leaf (.leaf 491889141)))) (.split (.leaf (.leaf 455723024)) (.split (.split (.leaf (.split (.split (.leaf 346300704) (.leaf 504675288)) (.leaf 542439802))) (.leaf (.leaf 334403848))) (.leaf (.leaf 384806704)))))

theorem h23_5_146 : Box.replay (testDisk 30) 23 5 18 p23_5_146 b23_5_146 = true := by decide +kernel


end Borcea.DataRank.Replay
