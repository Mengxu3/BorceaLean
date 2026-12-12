import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_2_1 : Plan := (.split (.split (.leaf (.leaf 547584327)) (.leaf (.split (.split (.leaf 424386528) (.leaf 566840885)) (.leaf 652084691)))) (.split (.leaf (.split (.leaf 329209442) (.leaf 503012737))) (.leaf (.leaf 297762898))))

theorem h23_2_1 : Box.replay (testDisk 30) 23 2 21 p23_2_1 b23_2_1 = true := by decide +kernel


def p23_3_1 : Plan := (.split (.split (.leaf (.leaf 428141952)) (.split (.leaf (.split (.split (.leaf 484569500) (.leaf 575330090)) (.split (.split (.leaf 635465823) (.leaf 660903812)) (.split (.split (.leaf 684703798) (.leaf 695766462)) (.split (.leaf 706517444) (.leaf 716436720)))))) (.leaf (.leaf 539921953)))) (.split (.split (.leaf (.leaf 341134974)) (.leaf (.leaf 478658242))) (.leaf (.leaf 377832188))))

theorem h23_3_1 : Box.replay (testDisk 30) 23 3 20 p23_3_1 b23_3_1 = true := by decide +kernel


def p23_4_2 : Plan := (.split (.split (.leaf (.leaf 421530419)) (.split (.leaf (.split (.split (.leaf 455036970) (.leaf 530406614)) (.leaf 565231797))) (.split (.split (.leaf (.leaf 354480911)) (.leaf (.leaf 369496829))) (.leaf (.leaf 432463433))))) (.split (.split (.leaf (.leaf 177870394)) (.leaf (.leaf 254914543))) (.split (.leaf (.leaf 502458911)) (.leaf (.leaf 318501260)))))

theorem h23_4_2 : Box.replay (testDisk 30) 23 4 19 p23_4_2 b23_4_2 = true := by decide +kernel


end Borcea.DataRank.Replay
