import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_64 : Plan := (.leaf (.leaf 220785432))

theorem h6_2_64 : Box.replay (testDisk 30) 6 2 4 p6_2_64 b6_2_64 = true := by decide +kernel

def p6_2_520 : Plan := (.leaf (.split (.leaf 230395888) (.leaf 375776884)))

theorem h6_2_520 : Box.replay (testDisk 30) 6 2 4 p6_2_520 b6_2_520 = true := by decide +kernel

def p6_2_4168 : Plan := (.split (.split (.split (.leaf (.split (.leaf 254085386) (.leaf 404430961))) (.leaf (.split (.split (.leaf 265283889) (.leaf 354853824)) (.leaf 423643424)))) (.leaf (.split (.split (.split (.split (.leaf 248559210) (.leaf 274258383)) (.leaf 297100678)) (.leaf 340305928)) (.leaf 410115063)))) (.leaf (.leaf 366483242)))

theorem h6_2_4168 : Box.replay (testDisk 30) 6 2 4 p6_2_4168 b6_2_4168 = true := by decide +kernel

def p6_2_4169 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 277080477) (.leaf 371285690)) (.leaf 442461212))) (.leaf (.split (.split (.split (.split (.leaf 284805391) (.leaf 313413422)) (.leaf 338750816)) (.leaf 384447064)) (.leaf 458141282)))) (.split (.leaf (.split (.split (.leaf 279852605) (.leaf 374018828)) (.leaf 445426023))) (.leaf (.split (.split (.split (.leaf 285475992) (.leaf 340265824)) (.leaf 385574312)) (.leaf 459688226))))) (.leaf (.leaf 348321569)))

theorem h6_2_4169 : Box.replay (testDisk 30) 6 2 4 p6_2_4169 b6_2_4169 = true := by decide +kernel


def p6_2_2085 : Plan := (.split (.leaf (.split (.split (.split (.leaf 243529225) (.leaf 291730450)) (.leaf 335456392)) (.leaf 407024994))) (.split (.split (.split (.leaf (.split (.split (.leaf 280856356) (.leaf 375321512)) (.leaf 446344064))) (.leaf (.split (.split (.leaf 284610240) (.leaf 386186848)) (.leaf 460573436)))) (.split (.leaf (.split (.leaf 279291353) (.leaf 446880288))) (.leaf (.split (.split (.leaf 281857499) (.leaf 385589219)) (.leaf 460705419))))) (.leaf (.split (.leaf 329308164) (.leaf 501841145)))))

theorem h6_2_2085 : Box.replay (testDisk 30) 6 2 4 p6_2_2085 b6_2_2085 = true := by decide +kernel


def p6_2_1043 : Plan := (.leaf (.split (.leaf 326703616) (.leaf 500616838)))

theorem h6_2_1043 : Box.replay (testDisk 30) 6 2 4 p6_2_1043 b6_2_1043 = true := by decide +kernel


def p6_2_522 : Plan := (.split (.split (.leaf (.split (.split (.leaf 211097856) (.leaf 293253151)) (.leaf 358980549))) (.split (.leaf (.leaf 208663557)) (.leaf (.leaf 235877871)))) (.leaf (.leaf 324051099)))

theorem h6_2_522 : Box.replay (testDisk 30) 6 2 4 p6_2_522 b6_2_522 = true := by decide +kernel

def p6_2_1046 : Plan := (.split (.split (.leaf (.split (.split (.leaf 248491384) (.leaf 342046635)) (.leaf 412399482))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 268418144) (.leaf 299253255)) (.leaf 326257645)) (.leaf 374170124)) (.leaf 450935428))) (.leaf (.split (.split (.split (.leaf 267893004) (.leaf 326142312)) (.leaf 374675376)) (.leaf 451347762)))) (.leaf (.split (.leaf 306606338) (.leaf 488466724))))) (.split (.leaf (.split (.leaf 246857878) (.leaf 414906926))) (.leaf (.split (.split (.split (.leaf 266403536) (.leaf 327108912)) (.leaf 374370524)) (.leaf 450829692)))))

theorem h6_2_1046 : Box.replay (testDisk 30) 6 2 4 p6_2_1046 b6_2_1046 = true := by decide +kernel

def p6_2_1047 : Plan := (.leaf (.split (.split (.leaf 281835458) (.leaf 396750083)) (.leaf 475208284)))

theorem h6_2_1047 : Box.replay (testDisk 30) 6 2 4 p6_2_1047 b6_2_1047 = true := by decide +kernel


def p6_2_131 : Plan := (.leaf (.split (.split (.split (.split (.leaf 277452194) (.leaf 313255920)) (.leaf 345726858)) (.leaf 396810136)) (.leaf 474145512)))

theorem h6_2_131 : Box.replay (testDisk 30) 6 2 4 p6_2_131 b6_2_131 = true := by decide +kernel


def p6_2_66 : Plan := (.leaf (.leaf 133389821))

theorem h6_2_66 : Box.replay (testDisk 30) 6 2 4 p6_2_66 b6_2_66 = true := by decide +kernel

def p6_2_268 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 202595264) (.leaf 286390989)) (.leaf 354345658))) (.leaf (.split (.leaf 207287350) (.leaf 359775005)))) (.leaf (.leaf 278848508))) (.split (.split (.split (.leaf (.split (.leaf 250057644) (.leaf 419626328))) (.leaf (.leaf 348550484))) (.leaf (.split (.split (.leaf 281302502) (.leaf 381946244)) (.leaf 455784292)))) (.leaf (.split (.split (.split (.leaf 262031926) (.leaf 328857109)) (.leaf 381101597)) (.leaf 460012027)))))

theorem h6_2_268 : Box.replay (testDisk 30) 6 2 4 p6_2_268 b6_2_268 = true := by decide +kernel


end Borcea.DataRank.Replay
