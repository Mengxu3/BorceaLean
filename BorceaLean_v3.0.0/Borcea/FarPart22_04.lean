import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_5_26 : Plan := (.split (.split (.split (.leaf (.split (.leaf 421383157) (.leaf 556057132))) (.leaf (.split (.leaf 292215570) (.leaf 535338929)))) (.leaf (.split (.leaf 356890054) (.leaf 538002395)))) (.split (.split (.leaf (.split (.split (.split (.leaf 306330404) (.leaf 468728276)) (.leaf 510868461)) (.leaf 556057132))) (.leaf (.split (.split (.split (.leaf 219389380) (.leaf 406980189)) (.leaf 499204556)) (.leaf 544266317)))) (.leaf (.split (.split (.split (.split (.leaf 241527760) (.leaf 332989114)) (.leaf 404881111)) (.leaf 497448900)) (.leaf 538002395)))))

theorem h22_5_26 : Box.replay (testDisk 30) 22 5 17 p22_5_26 b22_5_26 = true := by decide +kernel

def p22_5_27 : Plan := (.split (.split (.leaf (.split (.leaf 202719950) (.leaf 523760736))) (.leaf (.split (.leaf 205632384) (.leaf 517118091)))) (.leaf (.split (.split (.leaf 174093200) (.leaf 491004330)) (.leaf 534263527))))

theorem h22_5_27 : Box.replay (testDisk 30) 22 5 17 p22_5_27 b22_5_27 = true := by decide +kernel


def p22_5_7 : Plan := (.split (.split (.leaf (.leaf 507382948)) (.leaf (.split (.split (.split (.split (.leaf 231865952) (.leaf 359521346)) (.leaf 457834304)) (.leaf 514284008)) (.leaf 570232100)))) (.split (.split (.split (.leaf (.split (.split (.leaf 263110156) (.leaf 513246992)) (.leaf 564855934))) (.leaf (.split (.leaf 286236355) (.leaf 559224773)))) (.leaf (.split (.split (.leaf 186638271) (.leaf 503605774)) (.leaf 554796422)))) (.leaf (.split (.split (.split (.leaf 204891022) (.leaf 454714829)) (.leaf 517191728)) (.leaf 576900001)))))

theorem h22_5_7 : Box.replay (testDisk 30) 22 5 17 p22_5_7 b22_5_7 = true := by decide +kernel



end Borcea.DataRank.Replay
