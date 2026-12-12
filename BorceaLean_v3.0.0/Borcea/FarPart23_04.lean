import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_5_100 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 337358086) (.leaf 492754720)) (.leaf 521130484)) (.leaf 571598211))) (.leaf (.split (.split (.leaf 343928626) (.leaf 525706550)) (.leaf 579020852)))) (.leaf (.split (.split (.leaf 364765156) (.leaf 525912596)) (.leaf 575904092)))) (.leaf (.split (.split (.split (.split (.leaf 278946284) (.leaf 392770688)) (.leaf 480489200)) (.leaf 517334224)) (.leaf 570372640))))

theorem h23_5_100 : Box.replay (testDisk 30) 23 5 18 p23_5_100 b23_5_100 = true := by decide +kernel

def p23_5_101 : Plan := (.split (.leaf (.split (.split (.leaf 383434699) (.leaf 539098400)) (.leaf 596882262))) (.leaf (.split (.split (.leaf 346071237) (.leaf 529311536)) (.leaf 584758062))))

theorem h23_5_101 : Box.replay (testDisk 30) 23 5 18 p23_5_101 b23_5_101 = true := by decide +kernel


def p23_5_51 : Plan := (.split (.split (.leaf (.split (.split (.leaf 372253383) (.leaf 523545154)) (.leaf 571014218))) (.leaf (.split (.split (.leaf 335048024) (.leaf 523910656)) (.leaf 576017298)))) (.leaf (.split (.split (.split (.leaf 262184993) (.leaf 460895728)) (.leaf 512759976)) (.leaf 563448586))))

theorem h23_5_51 : Box.replay (testDisk 30) 23 5 18 p23_5_51 b23_5_51 = true := by decide +kernel



end Borcea.DataRank.Replay
