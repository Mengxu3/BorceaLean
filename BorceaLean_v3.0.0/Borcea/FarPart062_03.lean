import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_4621 : Plan := (.split (.leaf (.split (.split (.split (.leaf 331980366) (.leaf 401252058)) (.leaf 453910960)) (.leaf 531639961))) (.leaf (.split (.split (.split (.leaf 374398888) (.leaf 436665958)) (.leaf 486615236)) (.leaf 559369128))))

theorem h6_2_4621 : Box.replay (testDisk 30) 6 2 4 p6_2_4621 b6_2_4621 = true := by decide +kernel


def p6_2_2311 : Plan := (.leaf (.split (.split (.split (.split (.leaf 372331472) (.leaf 405458796)) (.leaf 434419384)) (.leaf 483161908)) (.leaf 555846940)))

theorem h6_2_2311 : Box.replay (testDisk 30) 6 2 4 p6_2_2311 b6_2_2311 = true := by decide +kernel


def p6_2_578 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 329981940) (.leaf 499146244))) (.leaf (.split (.leaf 402455058) (.leaf 551494822)))) (.leaf (.split (.split (.split (.leaf 334200400) (.leaf 395863387)) (.leaf 445796398)) (.leaf 519605072)))) (.leaf (.split (.leaf 387118036) (.leaf 541764264)))) (.leaf (.split (.split (.leaf 421593910) (.leaf 515507687)) (.leaf 578223924))))

theorem h6_2_578 : Box.replay (testDisk 30) 6 2 4 p6_2_578 b6_2_578 = true := by decide +kernel

def p6_2_579 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 306161711) (.leaf 343323054)) (.leaf 375059432)) (.leaf 428125512)) (.leaf 506318212))) (.leaf (.split (.leaf 388974448) (.leaf 546054678)))) (.leaf (.split (.leaf 426932263) (.leaf 581839122))))

theorem h6_2_579 : Box.replay (testDisk 30) 6 2 4 p6_2_579 b6_2_579 = true := by decide +kernel


def p6_2_580 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 442697610) (.leaf 471408706)) (.leaf 496141432)) (.leaf 539513328)) (.split (.leaf 603320412) (.leaf 648109724)))) (.leaf (.split (.split (.split (.leaf 459158912) (.leaf 510430512)) (.leaf 552474659)) (.split (.leaf 613877830) (.leaf 657077108))))) (.leaf (.split (.split (.leaf 474519029) (.leaf 562515060)) (.leaf 621217725)))) (.leaf (.split (.split (.split (.leaf 491824032) (.leaf 541966651)) (.leaf 581909748)) (.split (.leaf 639438760) (.split (.leaf 684412047) (.leaf 705055060))))))

theorem h6_2_580 : Box.replay (testDisk 30) 6 2 4 p6_2_580 b6_2_580 = true := by decide +kernel

def p6_2_581 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 446221400) (.leaf 475785280)) (.leaf 501484016)) (.leaf 545581650)) (.split (.leaf 609079644) (.leaf 654327024)))) (.leaf (.split (.split (.split (.leaf 436923111) (.leaf 493642993)) (.leaf 538172013)) (.split (.leaf 603926216) (.leaf 649106794))))) (.leaf (.split (.split (.leaf 474224974) (.leaf 564312127)) (.leaf 622309343)))) (.leaf (.split (.split (.split (.leaf 495872797) (.leaf 547771501)) (.leaf 587408488)) (.split (.leaf 646000790) (.split (.leaf 691641198) (.leaf 713586082))))))

theorem h6_2_581 : Box.replay (testDisk 30) 6 2 4 p6_2_581 b6_2_581 = true := by decide +kernel


def p6_2_291 : Plan := (.leaf (.split (.split (.leaf 481256595) (.leaf 568281112)) (.leaf 626265692)))

theorem h6_2_291 : Box.replay (testDisk 30) 6 2 4 p6_2_291 b6_2_291 = true := by decide +kernel


def p6_2_1168 : Plan := (.split (.leaf (.split (.split (.split (.leaf 326025149) (.leaf 393145336)) (.leaf 446413402)) (.leaf 522369263))) (.split (.split (.leaf (.split (.leaf 320613693) (.leaf 506277598))) (.leaf (.split (.split (.leaf 323982740) (.leaf 442926832)) (.leaf 519207332)))) (.leaf (.split (.split (.split (.leaf 304732570) (.leaf 377459430)) (.leaf 431662980)) (.leaf 511299868)))))

theorem h6_2_1168 : Box.replay (testDisk 30) 6 2 4 p6_2_1168 b6_2_1168 = true := by decide +kernel

def p6_2_4676 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 332322288) (.leaf 371958856)) (.leaf 404069460)) (.leaf 458306048)) (.leaf 536960418))) (.leaf (.split (.split (.split (.split (.leaf 331398461) (.leaf 370896384)) (.leaf 403610192)) (.leaf 457698764)) (.leaf 536654257)))) (.leaf (.split (.split (.leaf 364557926) (.leaf 476633390)) (.leaf 550507585)))) (.leaf (.split (.split (.leaf 408156580) (.leaf 513417500)) (.leaf 581862952))))

theorem h6_2_4676 : Box.replay (testDisk 30) 6 2 4 p6_2_4676 b6_2_4676 = true := by decide +kernel

def p6_2_4677 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 326427538) (.leaf 366917420)) (.leaf 399537283)) (.leaf 454592746)) (.leaf 533671908))) (.leaf (.split (.split (.leaf 392198264) (.leaf 501467494)) (.leaf 572782849))))

theorem h6_2_4677 : Box.replay (testDisk 30) 6 2 4 p6_2_4677 b6_2_4677 = true := by decide +kernel



end Borcea.DataRank.Replay
