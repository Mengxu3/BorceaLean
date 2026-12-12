import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_464 : Plan := (.split (.split (.split (.leaf (.split (.leaf 283601776) (.leaf 520027240))) (.leaf (.split (.split (.leaf 261369365) (.leaf 432029599)) (.leaf 529089234)))) (.leaf (.split (.split (.split (.split (.leaf 253721896) (.leaf 304416012)) (.leaf 348673414)) (.leaf 423610954)) (.leaf 523147254)))) (.split (.split (.leaf (.split (.leaf 252889290) (.leaf 502902720))) (.leaf (.split (.leaf 289243236) (.leaf 536794927)))) (.split (.leaf (.split (.leaf 245264509) (.leaf 496349296))) (.leaf (.split (.split (.leaf 263507826) (.leaf 427552954)) (.leaf 524096187))))))

theorem h6_2_464 : Box.replay (testDisk 30) 6 2 4 p6_2_464 b6_2_464 = true := by decide +kernel

def p6_2_465 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 297254172) (.leaf 467259368)) (.leaf 559274452))) (.leaf (.leaf 477019538))) (.split (.leaf (.split (.split (.split (.leaf 268999364) (.leaf 376129356)) (.leaf 449794318)) (.leaf 547474304))) (.leaf (.leaf 451584903)))) (.leaf (.split (.leaf 425734128) (.leaf 618742656))))

theorem h6_2_465 : Box.replay (testDisk 30) 6 2 4 p6_2_465 b6_2_465 = true := by decide +kernel


def p6_2_466 : Plan := (.split (.leaf (.split (.split (.split (.leaf 255839536) (.leaf 350181204)) (.leaf 423113336)) (.leaf 521503352))) (.split (.split (.leaf (.split (.leaf 247868575) (.leaf 494469436))) (.leaf (.split (.leaf 253298368) (.leaf 518042017)))) (.leaf (.split (.split (.split (.split (.leaf 218080990) (.leaf 266259213)) (.leaf 311148979)) (.leaf 391013816)) (.leaf 497661412)))))

theorem h6_2_466 : Box.replay (testDisk 30) 6 2 4 p6_2_466 b6_2_466 = true := by decide +kernel

def p6_2_467 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 261302241) (.leaf 366081978)) (.leaf 443684978)) (.leaf 543357336))) (.leaf (.leaf 417081363))) (.split (.leaf (.split (.split (.leaf 253755286) (.leaf 435839226)) (.leaf 537689152))) (.leaf (.split (.leaf 374334862) (.leaf 599713576))))) (.leaf (.split (.split (.leaf 340229790) (.leaf 498402448)) (.leaf 583776353))))

theorem h6_2_467 : Box.replay (testDisk 30) 6 2 4 p6_2_467 b6_2_467 = true := by decide +kernel


def p6_2_117 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 250445307) (.leaf 300153186)) (.leaf 347895060)) (.leaf 419694175)) (.leaf 516174597))) (.split (.leaf (.split (.leaf 252889290) (.leaf 495965074))) (.leaf (.leaf 444107904)))) (.leaf (.leaf 417815262))) (.leaf (.leaf 499716768))) (.split (.split (.split (.split (.leaf (.leaf 244830498)) (.leaf (.leaf 410596929))) (.split (.leaf (.leaf 237345352)) (.leaf (.leaf 366937388)))) (.leaf (.leaf 329548130))) (.leaf (.leaf 463835652))))

theorem h6_2_117 : Box.replay (testDisk 30) 6 2 4 p6_2_117 b6_2_117 = true := by decide +kernel


def p6_2_59 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 479080222) (.leaf 520750110)) (.leaf 554256352)) (.leaf 606794988)) (.split (.leaf 679238044) (.leaf 738061286)))) (.split (.leaf (.split (.leaf 461843930) (.leaf 657083968))) (.leaf (.split (.leaf 574056980) (.leaf 740456892))))) (.leaf (.leaf 568924109)))

theorem h6_2_59 : Box.replay (testDisk 30) 6 2 4 p6_2_59 b6_2_59 = true := by decide +kernel


def p6_2_15 : Plan := (.split (.leaf (.leaf 498905816)) (.leaf (.split (.split (.split (.split (.leaf 356357202) (.leaf 399168553)) (.leaf 436604758)) (.leaf 493940934)) (.leaf 575218224))))

theorem h6_2_15 : Box.replay (testDisk 30) 6 2 4 p6_2_15 b6_2_15 = true := by decide +kernel



end Borcea.DataRank.Replay
