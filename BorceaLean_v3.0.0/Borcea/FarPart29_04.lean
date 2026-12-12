import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_7_28 : Plan := (.split (.split (.leaf (.leaf 427915961)) (.split (.split (.split (.leaf (.split (.split (.split (.leaf 134771200) (.leaf 333015152)) (.leaf 477941660)) (.leaf 513101126))) (.leaf (.split (.split (.split (.leaf 138933376) (.leaf 331358305)) (.leaf 472505529)) (.leaf 511798152)))) (.leaf (.leaf 498450983))) (.split (.leaf (.leaf 491179696)) (.leaf (.split (.split (.split (.split (.leaf 128403964) (.leaf 239856921)) (.leaf 331896421)) (.leaf 480351260)) (.leaf 514013796)))))) (.leaf (.leaf 494562584)))

theorem h29_7_28 : Box.replay (testDisk 30) 29 7 22 p29_7_28 b29_7_28 = true := by decide +kernel

def p29_7_232 : Plan := (.split (.split (.leaf (.split (.split (.leaf 142989516) (.leaf 470450046)) (.leaf 511040011))) (.leaf (.split (.leaf 140702121) (.leaf 509278244)))) (.split (.split (.leaf (.split (.split (.leaf 134854520) (.leaf 476356625)) (.leaf 512850632))) (.leaf (.split (.split (.leaf 133132192) (.leaf 470396220)) (.leaf 511544774)))) (.leaf (.split (.leaf 144760997) (.leaf 513905457)))))

theorem h29_7_232 : Box.replay (testDisk 30) 29 7 22 p29_7_232 b29_7_232 = true := by decide +kernel


end Borcea.DataRank.Replay
