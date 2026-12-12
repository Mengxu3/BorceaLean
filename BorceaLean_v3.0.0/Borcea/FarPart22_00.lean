import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_2_1 : Plan := (.split (.split (.leaf (.leaf 537476981)) (.leaf (.split (.split (.leaf 411282474) (.leaf 557315120)) (.leaf 645032115)))) (.split (.leaf (.split (.leaf 317453144) (.leaf 496049219))) (.leaf (.leaf 290001143))))

theorem h22_2_1 : Box.replay (testDisk 30) 22 2 20 p22_2_1 b22_2_1 = true := by decide +kernel


def p22_3_1 : Plan := (.split (.split (.leaf (.leaf 399420885)) (.split (.split (.leaf (.leaf 524271853)) (.leaf (.leaf 596512120))) (.leaf (.leaf 535381070)))) (.split (.split (.leaf (.leaf 312976438)) (.leaf (.leaf 479599566))) (.leaf (.leaf 367298250))))

theorem h22_3_1 : Box.replay (testDisk 30) 22 3 19 p22_3_1 b22_3_1 = true := by decide +kernel


def p22_4_2 : Plan := (.split (.split (.leaf (.leaf 375568060)) (.split (.leaf (.split (.split (.split (.leaf 401001980) (.leaf 487682804)) (.leaf 516996720)) (.leaf 552217207))) (.split (.split (.leaf (.leaf 373155401)) (.leaf (.leaf 341816784))) (.leaf (.leaf 389401760))))) (.split (.split (.leaf (.leaf 176462711)) (.leaf (.leaf 221342216))) (.split (.leaf (.leaf 498231128)) (.leaf (.leaf 312433516)))))

theorem h22_4_2 : Box.replay (testDisk 30) 22 4 18 p22_4_2 b22_4_2 = true := by decide +kernel


end Borcea.DataRank.Replay
