import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_4609 : Plan := (.split (.leaf (.split (.leaf 336609228) (.leaf 516619704))) (.leaf (.split (.split (.split (.leaf 328857109) (.leaf 393896861)) (.leaf 445347900)) (.leaf 522215862))))

theorem h6_2_4609 : Box.replay (testDisk 30) 6 2 4 p6_2_4609 b6_2_4609 = true := by decide +kernel


def p6_2_4610 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 293125605) (.leaf 397577278)) (.leaf 473410012))) (.leaf (.split (.split (.leaf 299494148) (.leaf 407264562)) (.leaf 483517056)))) (.leaf (.split (.split (.leaf 327954999) (.leaf 437101852)) (.leaf 510743393)))) (.leaf (.split (.split (.split (.leaf 290819872) (.leaf 351864838)) (.leaf 400912598)) (.leaf 477414890)))) (.leaf (.split (.split (.split (.split (.leaf 319404666) (.leaf 351870571)) (.leaf 379099598)) (.leaf 428983944)) (.leaf 504728588))))

theorem h6_2_4610 : Box.replay (testDisk 30) 6 2 4 p6_2_4610 b6_2_4610 = true := by decide +kernel

def p6_2_4611 : Plan := (.split (.leaf (.split (.split (.leaf 323187424) (.leaf 433431343)) (.leaf 507630636))) (.leaf (.split (.split (.leaf 332459086) (.leaf 447415760)) (.leaf 520939865))))

theorem h6_2_4611 : Box.replay (testDisk 30) 6 2 4 p6_2_4611 b6_2_4611 = true := by decide +kernel


def p6_2_9224 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 335048687) (.leaf 366734269)) (.leaf 394773120)) (.leaf 444140794)) (.leaf 519214112))) (.leaf (.split (.split (.leaf 376266624) (.leaf 476756640)) (.leaf 547152480)))) (.leaf (.split (.split (.split (.split (.leaf 357810464) (.leaf 390193418)) (.leaf 420422464)) (.leaf 470486298)) (.leaf 545023952)))) (.leaf (.split (.split (.split (.leaf 367657792) (.leaf 424615570)) (.leaf 470258034)) (.leaf 540852694))))

theorem h6_2_9224 : Box.replay (testDisk 30) 6 2 4 p6_2_9224 b6_2_9224 = true := by decide +kernel

def p6_2_9225 : Plan := (.leaf (.split (.split (.split (.split (.leaf 388638592) (.leaf 419249142)) (.leaf 445407072)) (.leaf 491906496)) (.leaf 561988588)))

theorem h6_2_9225 : Box.replay (testDisk 30) 6 2 4 p6_2_9225 b6_2_9225 = true := by decide +kernel


def p6_2_4613 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 351998452) (.leaf 462902592)) (.leaf 537259954))) (.leaf (.split (.split (.leaf 395032445) (.leaf 495863488)) (.leaf 563991452)))) (.split (.leaf (.split (.split (.leaf 343323054) (.leaf 458508939)) (.leaf 533387295))) (.leaf (.split (.split (.leaf 387588753) (.leaf 490414804)) (.leaf 558440448))))) (.leaf (.split (.split (.leaf 384964632) (.leaf 488240044)) (.leaf 556952943)))) (.leaf (.split (.split (.leaf 407265208) (.leaf 509216847)) (.leaf 576565712))))

theorem h6_2_4613 : Box.replay (testDisk 30) 6 2 4 p6_2_4613 b6_2_4613 = true := by decide +kernel


def p6_2_2307 : Plan := (.split (.split (.leaf (.split (.split (.leaf 396013929) (.leaf 490835788)) (.leaf 556779600))) (.leaf (.split (.leaf 449885585) (.leaf 596099780)))) (.leaf (.split (.split (.split (.leaf 405886404) (.leaf 461425028)) (.leaf 507524896)) (.leaf 574377328))))

theorem h6_2_2307 : Box.replay (testDisk 30) 6 2 4 p6_2_2307 b6_2_2307 = true := by decide +kernel


def p6_2_1154 : Plan := (.split (.leaf (.split (.split (.split (.leaf 326703616) (.leaf 392692676)) (.leaf 444212606)) (.leaf 520337892))) (.split (.split (.leaf (.split (.leaf 321389078) (.leaf 506961088))) (.leaf (.split (.split (.leaf 328857109) (.leaf 443297919)) (.leaf 519186119)))) (.leaf (.split (.split (.split (.leaf 308423104) (.leaf 377797240)) (.leaf 429678270)) (.leaf 509380888)))))

theorem h6_2_1154 : Box.replay (testDisk 30) 6 2 4 p6_2_1154 b6_2_1154 = true := by decide +kernel

def p6_2_4620 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 337497984) (.leaf 374091902)) (.leaf 405585592)) (.leaf 457489836)) (.leaf 534371297))) (.leaf (.split (.split (.split (.split (.leaf 336713832) (.leaf 373125920)) (.leaf 405249318)) (.leaf 457446054)) (.leaf 534122658)))) (.leaf (.split (.split (.leaf 365960319) (.leaf 475400490)) (.leaf 546542822)))) (.leaf (.split (.split (.leaf 392817518) (.leaf 498981884)) (.leaf 568261504))))

theorem h6_2_4620 : Box.replay (testDisk 30) 6 2 4 p6_2_4620 b6_2_4620 = true := by decide +kernel


end Borcea.DataRank.Replay
