import Borcea.FarBoxes073
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_3_215 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.split (.leaf 33099554) (.leaf 99208439)) (.leaf 158589724))) (.split (.leaf (.leaf 45093625)) (.leaf (.leaf 134378384)))) (.leaf (.leaf 116511693))) (.leaf (.leaf 215075247))) (.split (.split (.split (.split (.leaf (.leaf 43177180)) (.leaf (.leaf 88670174))) (.split (.leaf (.leaf 38412192)) (.leaf (.leaf 40364166)))) (.split (.leaf (.leaf 72592328)) (.split (.leaf (.leaf 36613296)) (.leaf (.leaf 167351336))))) (.leaf (.leaf 141803014)))) (.leaf (.leaf 105132902)))

theorem h7_3_215 : Box.replay (testDisk 30) 7 3 4 p7_3_215 b7_3_215 = true := by decide +kernel


def p7_3_108 : Plan := (.split (.split (.split (.leaf (.leaf 144207068)) (.split (.leaf (.split (.split (.leaf 74470036) (.leaf 173890684)) (.leaf 254850032))) (.leaf (.leaf 241405280)))) (.leaf (.leaf 258400680))) (.leaf (.leaf 314666882)))

theorem h7_3_108 : Box.replay (testDisk 30) 7 3 4 p7_3_108 b7_3_108 = true := by decide +kernel

def p7_3_872 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.split (.leaf 63489780) (.leaf 155294637)) (.leaf 235411774))) (.leaf (.leaf 131882789))) (.leaf (.leaf 182227658))) (.split (.split (.split (.leaf (.split (.split (.leaf 62509528) (.leaf 154454104)) (.leaf 230942943))) (.leaf (.split (.split (.split (.split (.leaf 59739544) (.leaf 84946186)) (.leaf 108691090)) (.leaf 151947286)) (.leaf 231699042)))) (.leaf (.leaf 82416320))) (.leaf (.leaf 142763182)))) (.leaf (.leaf 125053411))) (.leaf (.leaf 218882276)))

theorem h7_3_872 : Box.replay (testDisk 30) 7 3 4 p7_3_872 b7_3_872 = true := by decide +kernel

def p7_3_6984 : Plan := (.split (.split (.split (.split (.leaf (.leaf 65161676)) (.leaf (.leaf 67920080))) (.split (.leaf (.leaf 66915652)) (.leaf (.split (.leaf 66038664) (.leaf 233966681))))) (.split (.leaf (.split (.split (.split (.leaf 59739544) (.leaf 108691090)) (.leaf 151947286)) (.leaf 228691174))) (.split (.leaf (.leaf 62385904)) (.leaf (.leaf 114841781))))) (.leaf (.leaf 97468365)))

theorem h7_3_6984 : Box.replay (testDisk 30) 7 3 4 p7_3_6984 b7_3_6984 = true := by decide +kernel

def p7_3_6985 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 59611883) (.leaf 84846617)) (.leaf 108597188)) (.leaf 151885682)) (.leaf 228683172))) (.split (.split (.leaf (.split (.leaf 59611883) (.leaf 221099480))) (.leaf (.leaf 87655336))) (.split (.leaf (.leaf 60499168)) (.leaf (.split (.leaf 63268024) (.leaf 231701674)))))) (.split (.split (.leaf (.leaf 83214238)) (.split (.leaf (.split (.split (.leaf 64150144) (.leaf 162604200)) (.leaf 242158924))) (.leaf (.leaf 132772506)))) (.leaf (.leaf 124289056))))

theorem h7_3_6985 : Box.replay (testDisk 30) 7 3 4 p7_3_6985 b7_3_6985 = true := by decide +kernel


def p7_3_3493 : Plan := (.split (.leaf (.split (.leaf 80665840) (.leaf 263177012))) (.split (.split (.split (.leaf (.leaf 79625050)) (.split (.leaf (.leaf 59611883)) (.leaf (.leaf 132772506)))) (.leaf (.leaf 124289056))) (.leaf (.leaf 174601823))))

theorem h7_3_3493 : Box.replay (testDisk 30) 7 3 4 p7_3_3493 b7_3_3493 = true := by decide +kernel


def p7_3_1747 : Plan := (.leaf (.leaf 145968480))

theorem h7_3_1747 : Box.replay (testDisk 30) 7 3 4 p7_3_1747 b7_3_1747 = true := by decide +kernel


def p7_3_437 : Plan := (.leaf (.split (.split (.leaf 112881681) (.leaf 225471090)) (.leaf 314375138)))

theorem h7_3_437 : Box.replay (testDisk 30) 7 3 4 p7_3_437 b7_3_437 = true := by decide +kernel


def p7_3_219 : Plan := (.leaf (.leaf 272572645))

theorem h7_3_219 : Box.replay (testDisk 30) 7 3 4 p7_3_219 b7_3_219 = true := by decide +kernel


def p7_3_55 : Plan := (.leaf (.leaf 257058716))

theorem h7_3_55 : Box.replay (testDisk 30) 7 3 4 p7_3_55 b7_3_55 = true := by decide +kernel



end Borcea.DataRank.Replay
