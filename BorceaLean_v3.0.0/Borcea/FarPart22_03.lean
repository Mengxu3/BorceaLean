import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_5_97 : Plan := (.split (.leaf (.split (.leaf 365016150) (.leaf 545227009))) (.leaf (.split (.split (.split (.leaf 298679072) (.leaf 449043504)) (.leaf 503848933)) (.leaf 545227009))))

theorem h22_5_97 : Box.replay (testDisk 30) 22 5 17 p22_5_97 b22_5_97 = true := by decide +kernel


def p22_5_49 : Plan := (.split (.split (.leaf (.leaf 492470495)) (.leaf (.split (.leaf 260305630) (.leaf 539245455)))) (.split (.leaf (.leaf 265357909)) (.leaf (.leaf 264832492))))

theorem h22_5_49 : Box.replay (testDisk 30) 22 5 17 p22_5_49 b22_5_49 = true := by decide +kernel


def p22_5_50 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 287533590) (.leaf 470864276)) (.leaf 511204448)) (.leaf 560265728))) (.leaf (.split (.split (.leaf 297415332) (.leaf 516167007)) (.leaf 568042454)))) (.leaf (.split (.split (.split (.leaf 289695349) (.leaf 469247503)) (.leaf 511860351)) (.leaf 560638027)))) (.split (.leaf (.leaf 533138327)) (.leaf (.split (.split (.leaf 290711603) (.leaf 518348828)) (.leaf 571799318)))))

theorem h22_5_50 : Box.replay (testDisk 30) 22 5 17 p22_5_50 b22_5_50 = true := by decide +kernel

def p22_5_51 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 298679072) (.leaf 464935940)) (.leaf 510010232)) (.leaf 555581432))) (.leaf (.split (.split (.split (.leaf 272778348) (.leaf 463749874)) (.leaf 512068943)) (.leaf 562620367)))) (.split (.leaf (.split (.leaf 276820984) (.leaf 551141827))) (.leaf (.leaf 549249009))))

theorem h22_5_51 : Box.replay (testDisk 30) 22 5 17 p22_5_51 b22_5_51 = true := by decide +kernel



end Borcea.DataRank.Replay
