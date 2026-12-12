import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_201 : Plan := (.split (.leaf (.split (.split (.leaf 401768776) (.leaf 517496652)) (.leaf 589007666))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 412396213) (.leaf 451824336)) (.leaf 485997162)) (.leaf 539097682)) (.split (.leaf 613670954) (.leaf 663944275)))) (.leaf (.split (.split (.split (.leaf 407487400) (.leaf 481167952)) (.leaf 535898212)) (.leaf 610394976)))) (.leaf (.split (.split (.split (.leaf 415229264) (.leaf 486756224)) (.leaf 538296051)) (.leaf 611673885)))))

theorem h7_2_201 : Box.replay (testDisk 30) 7 2 5 p7_2_201 b7_2_201 = true := by decide +kernel


def p7_2_101 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 394094344) (.leaf 459840512)) (.leaf 509663362)) (.leaf 582126672))) (.leaf (.split (.leaf 541983802) (.leaf 672498865)))) (.split (.leaf (.split (.split (.leaf 384981044) (.leaf 502700254)) (.leaf 576572282))) (.leaf (.split (.leaf 509816780) (.leaf 652547764)))))

theorem h7_2_101 : Box.replay (testDisk 30) 7 2 5 p7_2_101 b7_2_101 = true := by decide +kernel


def p7_2_51 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 553780134) (.leaf 638086340)) (.split (.leaf 694034720) (.split (.leaf 743098396) (.leaf 765256832))))) (.leaf (.split (.leaf 619159498) (.leaf 750880881)))) (.split (.leaf (.split (.split (.leaf 518098435) (.leaf 616079616)) (.split (.leaf 675805002) (.leaf 726477982)))) (.leaf (.split (.leaf 615615494) (.leaf 751797704))))) (.leaf (.split (.leaf 602253432) (.leaf 725650341))))

theorem h7_2_51 : Box.replay (testDisk 30) 7 2 5 p7_2_51 b7_2_51 = true := by decide +kernel


def p7_2_13 : Plan := (.split (.leaf (.split (.leaf 538158644) (.leaf 658271081))) (.split (.split (.leaf (.split (.leaf 524248718) (.leaf 652498801))) (.leaf (.split (.split (.leaf 479706386) (.leaf 573027015)) (.leaf 633692808)))) (.leaf (.leaf 588173696))))

theorem h7_2_13 : Box.replay (testDisk 30) 7 2 5 p7_2_13 b7_2_13 = true := by decide +kernel


def p7_2_112 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 353441305) (.leaf 398004626)) (.leaf 436067570)) (.leaf 494261794)) (.leaf 575231523))) (.split (.split (.split (.leaf (.split (.split (.leaf 416557172) (.leaf 542639312)) (.leaf 615555278))) (.leaf (.split (.leaf 532181584) (.leaf 682175367)))) (.leaf (.split (.split (.leaf 510897790) (.leaf 607645010)) (.leaf 667460133)))) (.split (.split (.leaf (.split (.leaf 404265820) (.leaf 609435808))) (.leaf (.split (.leaf 482568384) (.leaf 654550730)))) (.leaf (.split (.split (.leaf 456317515) (.leaf 571585878)) (.leaf 639218504))))))

theorem h7_2_112 : Box.replay (testDisk 30) 7 2 5 p7_2_112 b7_2_112 = true := by decide +kernel

def p7_2_113 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 344252286) (.leaf 387135324)) (.leaf 422165374)) (.leaf 480374970)) (.leaf 562297289))) (.leaf (.split (.leaf 547879153) (.leaf 682622792))))

theorem h7_2_113 : Box.replay (testDisk 30) 7 2 5 p7_2_113 b7_2_113 = true := by decide +kernel


def p7_2_57 : Plan := (.split (.split (.leaf (.split (.leaf 360425607) (.leaf 573503980))) (.split (.leaf (.split (.split (.split (.split (.leaf 361390865) (.leaf 413209296)) (.leaf 453499544)) (.leaf 517553301)) (.leaf 602328540))) (.leaf (.split (.split (.leaf 347714320) (.leaf 507788096)) (.leaf 595110576))))) (.split (.leaf (.split (.leaf 317661716) (.leaf 546657165))) (.leaf (.split (.leaf 471688415) (.leaf 639166275)))))

theorem h7_2_57 : Box.replay (testDisk 30) 7 2 5 p7_2_57 b7_2_57 = true := by decide +kernel


def p7_2_29 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 588898922) (.leaf 674597000)) (.split (.leaf 739448055) (.leaf 794413056)))) (.split (.leaf (.split (.leaf 583951947) (.leaf 725382100))) (.leaf (.leaf 635753678)))) (.leaf (.leaf 637433772))) (.split (.split (.leaf (.split (.split (.leaf 479749500) (.leaf 601782878)) (.leaf 672021776))) (.leaf (.split (.leaf 593328280) (.leaf 773512968)))) (.leaf (.leaf 629322601))))

theorem h7_2_29 : Box.replay (testDisk 30) 7 2 5 p7_2_29 b7_2_29 = true := by decide +kernel



end Borcea.DataRank.Replay
