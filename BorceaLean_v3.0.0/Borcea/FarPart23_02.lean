import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_5_147 : Plan := (.leaf (.split (.leaf 415802732) (.leaf 546587170)))

theorem h23_5_147 : Box.replay (testDisk 30) 23 5 18 p23_5_147 b23_5_147 = true := by decide +kernel


def p23_5_37 : Plan := (.split (.leaf (.leaf 374808320)) (.split (.split (.leaf (.leaf 488694738)) (.leaf (.leaf 362946560))) (.leaf (.leaf 343964473))))

theorem h23_5_37 : Box.replay (testDisk 30) 23 5 18 p23_5_37 b23_5_37 = true := by decide +kernel


def p23_5_19 : Plan := (.split (.leaf (.leaf 467570960)) (.split (.leaf (.leaf 491983276)) (.leaf (.leaf 322799422))))

theorem h23_5_19 : Box.replay (testDisk 30) 23 5 18 p23_5_19 b23_5_19 = true := by decide +kernel


def p23_5_5 : Plan := (.split (.split (.split (.leaf (.leaf 166985792)) (.leaf (.leaf 350368286))) (.leaf (.leaf 188912583))) (.split (.leaf (.leaf 450825952)) (.leaf (.leaf 305378596))))

theorem h23_5_5 : Box.replay (testDisk 30) 23 5 18 p23_5_5 b23_5_5 = true := by decide +kernel


def p23_5_192 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 383064946) (.leaf 491121013)) (.leaf 513002373)) (.split (.leaf 553257930) (.leaf 589400368)))) (.leaf (.split (.split (.split (.split (.leaf 367678884) (.leaf 443729212)) (.leaf 490809795)) (.leaf 514293456)) (.split (.leaf 557050630) (.leaf 595664231))))) (.leaf (.split (.leaf 478657865) (.leaf 573671580)))) (.split (.split (.leaf (.split (.leaf 335438414) (.leaf 546994584))) (.leaf (.split (.leaf 339320646) (.leaf 553349997)))) (.leaf (.split (.leaf 392354316) (.leaf 557698362)))))

theorem h23_5_192 : Box.replay (testDisk 30) 23 5 18 p23_5_192 b23_5_192 = true := by decide +kernel


end Borcea.DataRank.Replay
