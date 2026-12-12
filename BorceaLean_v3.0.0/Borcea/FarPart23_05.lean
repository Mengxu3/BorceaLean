import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_5_13 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 366626429) (.leaf 488063777)) (.leaf 511725920)) (.leaf 549841794))) (.split (.split (.leaf (.split (.split (.leaf 383753210) (.leaf 525411182)) (.leaf 572092664))) (.leaf (.split (.leaf 285267918) (.leaf 556850540)))) (.leaf (.split (.split (.leaf 319701068) (.leaf 510433542)) (.leaf 552587883))))) (.split (.split (.leaf (.split (.leaf 265905194) (.leaf 535355388))) (.leaf (.leaf 269170553))) (.leaf (.split (.leaf 232132668) (.leaf 546889978)))))

theorem h23_5_13 : Box.replay (testDisk 30) 23 5 18 p23_5_13 b23_5_13 = true := by decide +kernel


def p23_5_7 : Plan := (.split (.split (.leaf (.leaf 491130573)) (.leaf (.split (.split (.split (.leaf 285676992) (.leaf 493194248)) (.leaf 526695707)) (.leaf 585060050)))) (.split (.split (.leaf (.split (.split (.split (.leaf 278553137) (.leaf 480954464)) (.leaf 519336736)) (.leaf 572965976))) (.leaf (.split (.leaf 249356980) (.leaf 568913462)))) (.leaf (.split (.split (.leaf 268388319) (.leaf 529952240)) (.leaf 592573556)))))

theorem h23_5_7 : Box.replay (testDisk 30) 23 5 18 p23_5_7 b23_5_7 = true := by decide +kernel



end Borcea.DataRank.Replay
