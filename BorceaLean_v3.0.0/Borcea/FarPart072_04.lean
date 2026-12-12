import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_194 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 446044179) (.leaf 474372574)) (.leaf 498772816)) (.split (.leaf 541164584) (.leaf 575361207))) (.split (.split (.leaf 603864141) (.leaf 628152438)) (.split (.leaf 649153940) (.leaf 667357536))))) (.leaf (.split (.leaf 527805806) (.leaf 649210114)))) (.leaf (.split (.split (.leaf 554817248) (.leaf 628868694)) (.split (.leaf 678094536) (.leaf 720799880)))))

theorem h7_2_194 : Box.replay (testDisk 30) 7 2 5 p7_2_194 b7_2_194 = true := by decide +kernel

def p7_2_195 : Plan := (.split (.leaf (.split (.split (.split (.leaf 406629052) (.leaf 468092135)) (.leaf 516518580)) (.leaf 586253785))) (.leaf (.split (.leaf 540618774) (.leaf 667654652))))

theorem h7_2_195 : Box.replay (testDisk 30) 7 2 5 p7_2_195 b7_2_195 = true := by decide +kernel


def p7_2_784 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 579366924) (.leaf 649679660)) (.split (.leaf 700274088) (.leaf 745056156)))) (.leaf (.split (.leaf 597586674) (.split (.leaf 716263943) (.leaf 762143878))))) (.leaf (.split (.split (.leaf 587385192) (.leaf 656856656)) (.split (.leaf 709610205) (.split (.leaf 755328274) (.leaf 775992841)))))) (.leaf (.split (.split (.leaf 593402678) (.leaf 661085698)) (.split (.leaf 712766313) (.leaf 758231451)))))

theorem h7_2_784 : Box.replay (testDisk 30) 7 2 5 p7_2_784 b7_2_784 = true := by decide +kernel

def p7_2_785 : Plan := (.leaf (.split (.split (.leaf 603019652) (.leaf 671985552)) (.split (.leaf 726254208) (.split (.leaf 774076137) (.split (.leaf 795411037) (.leaf 805553486))))))

theorem h7_2_785 : Box.replay (testDisk 30) 7 2 5 p7_2_785 b7_2_785 = true := by decide +kernel


def p7_2_393 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 582162188) (.leaf 654021976)) (.split (.leaf 706807360) (.split (.leaf 753212896) (.split (.leaf 773832800) (.leaf 783734205)))))) (.leaf (.split (.split (.leaf 578335002) (.leaf 650549489)) (.split (.leaf 703118043) (.leaf 749481500))))) (.leaf (.split (.split (.leaf 595284629) (.leaf 662236016)) (.split (.leaf 714962587) (.leaf 760356896))))) (.leaf (.split (.split (.leaf 606734139) (.leaf 675714181)) (.split (.leaf 731676334) (.split (.leaf 778656896) (.leaf 801051896))))))

theorem h7_2_393 : Box.replay (testDisk 30) 7 2 5 p7_2_393 b7_2_393 = true := by decide +kernel


def p7_2_197 : Plan := (.leaf (.split (.split (.leaf 596166821) (.leaf 664054592)) (.split (.leaf 715539515) (.leaf 761339747))))

theorem h7_2_197 : Box.replay (testDisk 30) 7 2 5 p7_2_197 b7_2_197 = true := by decide +kernel


def p7_2_396 : Plan := (.split (.split (.split (.leaf (.split (.leaf 564244139) (.split (.leaf 691887536) (.leaf 737312379)))) (.leaf (.split (.leaf 598904779) (.leaf 720805785)))) (.leaf (.split (.split (.leaf 590633708) (.leaf 660871680)) (.split (.leaf 712995440) (.leaf 759139740))))) (.split (.leaf (.split (.split (.leaf 544240344) (.leaf 628366119)) (.split (.leaf 683821632) (.split (.leaf 731507236) (.split (.leaf 753524672) (.leaf 763195933)))))) (.leaf (.split (.leaf 583838429) (.leaf 707224408)))))

theorem h7_2_396 : Box.replay (testDisk 30) 7 2 5 p7_2_396 b7_2_396 = true := by decide +kernel

def p7_2_397 : Plan := (.split (.leaf (.split (.leaf 617141096) (.split (.leaf 741280432) (.leaf 789331743)))) (.leaf (.split (.split (.leaf 603828438) (.leaf 676014624)) (.split (.leaf 733145099) (.leaf 782187236)))))

theorem h7_2_397 : Box.replay (testDisk 30) 7 2 5 p7_2_397 b7_2_397 = true := by decide +kernel


def p7_2_199 : Plan := (.leaf (.split (.leaf 593971752) (.leaf 713516946)))

theorem h7_2_199 : Box.replay (testDisk 30) 7 2 5 p7_2_199 b7_2_199 = true := by decide +kernel


def p7_2_200 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 396735683) (.leaf 432354172)) (.leaf 464480829)) (.leaf 515622959)) (.leaf 588425060))) (.split (.split (.split (.leaf (.split (.split (.leaf 436265322) (.leaf 548183416)) (.leaf 616587792))) (.leaf (.split (.leaf 525788753) (.leaf 668130702)))) (.split (.leaf (.split (.split (.leaf 432692981) (.leaf 545721584)) (.leaf 614540100))) (.leaf (.split (.leaf 503111425) (.leaf 656099304))))) (.leaf (.split (.split (.split (.leaf 483080264) (.leaf 539680996)) (.leaf 583305252)) (.split (.leaf 644400883) (.leaf 691815834))))))

theorem h7_2_200 : Box.replay (testDisk 30) 7 2 5 p7_2_200 b7_2_200 = true := by decide +kernel


end Borcea.DataRank.Replay
