import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_5_193 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 349173289) (.leaf 433629358)) (.leaf 489977600)) (.leaf 515162625)) (.leaf 560397130))) (.split (.leaf (.split (.split (.leaf 381554912) (.leaf 523962080)) (.leaf 571865216))) (.leaf (.split (.split (.leaf 346329774) (.leaf 519276038)) (.leaf 566978580))))) (.leaf (.split (.split (.leaf 421278840) (.leaf 528429842)) (.leaf 573671580)))) (.split (.leaf (.split (.split (.split (.leaf 304588827) (.leaf 479807004)) (.leaf 513196301)) (.leaf 560930598))) (.leaf (.split (.leaf 351428221) (.leaf 561996693)))))

theorem h23_5_193 : Box.replay (testDisk 30) 23 5 18 p23_5_193 b23_5_193 = true := by decide +kernel


def p23_5_97 : Plan := (.split (.leaf (.split (.leaf 430003312) (.leaf 559605966))) (.leaf (.split (.split (.leaf 369526668) (.leaf 517068100)) (.leaf 559605966))))

theorem h23_5_97 : Box.replay (testDisk 30) 23 5 18 p23_5_97 b23_5_97 = true := by decide +kernel


def p23_5_49 : Plan := (.split (.split (.leaf (.split (.leaf 297771448) (.leaf 546038742))) (.leaf (.leaf 509406044))) (.split (.leaf (.leaf 322233296)) (.leaf (.leaf 324695424))))

theorem h23_5_49 : Box.replay (testDisk 30) 23 5 18 p23_5_49 b23_5_49 = true := by decide +kernel



end Borcea.DataRank.Replay
