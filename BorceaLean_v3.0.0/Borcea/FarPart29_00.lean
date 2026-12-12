import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_2_1 : Plan := (.split (.split (.leaf (.leaf 591190846)) (.leaf (.leaf 494526172))) (.split (.leaf (.leaf 385812444)) (.leaf (.leaf 330734472))))

theorem h29_2_1 : Box.replay (testDisk 30) 29 2 27 p29_2_1 b29_2_1 = true := by decide +kernel


def p29_3_1 : Plan := (.split (.split (.leaf (.leaf 511766466)) (.leaf (.split (.split (.leaf 445961904) (.leaf 558202939)) (.split (.leaf 617062922) (.leaf 664659398))))) (.split (.leaf (.split (.split (.split (.leaf 250667960) (.leaf 314019780)) (.leaf 369335458)) (.leaf 457450476))) (.leaf (.leaf 421052068))))

theorem h29_3_1 : Box.replay (testDisk 30) 29 3 26 p29_3_1 b29_3_1 = true := by decide +kernel


def p29_4_1 : Plan := (.split (.split (.leaf (.split (.leaf 425860712) (.leaf 542173328))) (.split (.leaf (.leaf 163236950)) (.leaf (.leaf 422931719)))) (.split (.leaf (.leaf 415193088)) (.leaf (.leaf 566333451))))

theorem h29_4_1 : Box.replay (testDisk 30) 29 4 25 p29_4_1 b29_4_1 = true := by decide +kernel


def p29_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 476621946)) (.split (.leaf (.leaf 497041770)) (.split (.leaf (.leaf 395713960)) (.leaf (.leaf 344340540))))) (.split (.split (.leaf (.leaf 242337962)) (.leaf (.leaf 252837097))) (.leaf (.split (.split (.leaf 180748984) (.leaf 413874351)) (.leaf 510047656))))) (.split (.split (.split (.leaf (.leaf 467655920)) (.leaf (.leaf 461175491))) (.leaf (.split (.leaf 297051716) (.leaf 559103704)))) (.leaf (.split (.leaf 419734156) (.leaf 618102876)))))

theorem h29_5_1 : Box.replay (testDisk 30) 29 5 24 p29_5_1 b29_5_1 = true := by decide +kernel



end Borcea.DataRank.Replay
