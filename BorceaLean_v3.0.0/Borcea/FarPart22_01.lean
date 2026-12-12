import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_4_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 354690132) (.leaf 520039180)) (.leaf 564753188))) (.leaf (.split (.leaf 437595055) (.leaf 609032746)))) (.leaf (.leaf 492453734))) (.split (.leaf (.leaf 413631780)) (.leaf (.leaf 358905564)))) (.split (.leaf (.leaf 505618408)) (.leaf (.split (.leaf 478100390) (.leaf 643049110)))))

theorem h22_4_3 : Box.replay (testDisk 30) 22 4 18 p22_4_3 b22_4_3 = true := by decide +kernel


def p22_5_8 : Plan := (.leaf (.leaf 272687025))

theorem h22_5_8 : Box.replay (testDisk 30) 22 5 17 p22_5_8 b22_5_8 = true := by decide +kernel

def p22_5_18 : Plan := (.split (.split (.leaf (.leaf 463225874)) (.split (.split (.split (.leaf (.leaf 470557788)) (.split (.split (.leaf (.split (.split (.split (.leaf 372186408) (.leaf 485039524)) (.leaf 504772267)) (.leaf 540279689))) (.leaf (.split (.leaf 383317480) (.leaf 538991974)))) (.leaf (.leaf 466232841)))) (.split (.leaf (.leaf 485395474)) (.leaf (.split (.leaf 319830890) (.leaf 526330444))))) (.leaf (.split (.leaf 396341619) (.leaf 535695111))))) (.split (.leaf (.leaf 334770016)) (.leaf (.split (.split (.leaf 283229707) (.leaf 478843992)) (.leaf 514932766)))))

theorem h22_5_18 : Box.replay (testDisk 30) 22 5 17 p22_5_18 b22_5_18 = true := by decide +kernel


end Borcea.DataRank.Replay
