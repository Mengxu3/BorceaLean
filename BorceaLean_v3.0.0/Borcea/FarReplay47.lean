import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b45_2_1 : Box := Box.initial 45 2


def p45_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 527482281) (.leaf 617299492)) (.leaf 677970880))) (.leaf (.leaf 232146968)))

theorem h45_2_1 : Box.replay (testDisk 30) 45 2 43 p45_2_1 b45_2_1 = true := by decide +kernel


theorem ok45_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 2 (45-2) plan = true :=
  ⟨p45_2_1, h45_2_1⟩
def b45_3_1 : Box := Box.initial 45 3


def p45_3_1 : Plan := (.split (.split (.leaf (.leaf 563924583)) (.leaf (.leaf 536325428))) (.leaf (.leaf 276259098)))

theorem h45_3_1 : Box.replay (testDisk 30) 45 3 42 p45_3_1 b45_3_1 = true := by decide +kernel


theorem ok45_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 3 (45-3) plan = true :=
  ⟨p45_3_1, h45_3_1⟩
def b45_4_1 : Box := Box.initial 45 4


def p45_4_1 : Plan := (.split (.leaf (.split (.leaf 244053640) (.leaf 462819774))) (.leaf (.leaf 514171266)))

theorem h45_4_1 : Box.replay (testDisk 30) 45 4 41 p45_4_1 b45_4_1 = true := by decide +kernel


theorem ok45_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 4 (45-4) plan = true :=
  ⟨p45_4_1, h45_4_1⟩
def b45_5_1 : Box := Box.initial 45 5


def p45_5_1 : Plan := (.split (.split (.leaf (.leaf 507728174)) (.split (.leaf (.leaf 414817137)) (.leaf (.leaf 525977017)))) (.split (.leaf (.leaf 500766116)) (.leaf (.leaf 554907226))))

theorem h45_5_1 : Box.replay (testDisk 30) 45 5 40 p45_5_1 b45_5_1 = true := by decide +kernel


theorem ok45_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 5 (45-5) plan = true :=
  ⟨p45_5_1, h45_5_1⟩
def b45_6_1 : Box := Box.initial 45 6


def p45_6_1 : Plan := (.split (.leaf (.leaf 369097382)) (.split (.leaf (.leaf 453751152)) (.leaf (.leaf 510467138))))

theorem h45_6_1 : Box.replay (testDisk 30) 45 6 39 p45_6_1 b45_6_1 = true := by decide +kernel


theorem ok45_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 6 (45-6) plan = true :=
  ⟨p45_6_1, h45_6_1⟩
def b45_7_1 : Box := Box.initial 45 7


def p45_7_1 : Plan := (.split (.leaf (.leaf 493409360)) (.leaf (.leaf 518477256)))

theorem h45_7_1 : Box.replay (testDisk 30) 45 7 38 p45_7_1 b45_7_1 = true := by decide +kernel


theorem ok45_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 45 7 (45-7) plan = true :=
  ⟨p45_7_1, h45_7_1⟩
def b46_2_1 : Box := Box.initial 46 2


def p46_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 529180499) (.leaf 618440776)) (.leaf 678415584))) (.leaf (.leaf 234999516)))

theorem h46_2_1 : Box.replay (testDisk 30) 46 2 44 p46_2_1 b46_2_1 = true := by decide +kernel


theorem ok46_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 2 (46-2) plan = true :=
  ⟨p46_2_1, h46_2_1⟩
def b46_3_1 : Box := Box.initial 46 3


def p46_3_1 : Plan := (.split (.split (.leaf (.leaf 565903191)) (.leaf (.leaf 538458568))) (.leaf (.leaf 283564756)))

theorem h46_3_1 : Box.replay (testDisk 30) 46 3 43 p46_3_1 b46_3_1 = true := by decide +kernel


theorem ok46_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 3 (46-3) plan = true :=
  ⟨p46_3_1, h46_3_1⟩
def b46_4_1 : Box := Box.initial 46 4


def p46_4_1 : Plan := (.split (.leaf (.leaf 258617596)) (.leaf (.leaf 516932828)))

theorem h46_4_1 : Box.replay (testDisk 30) 46 4 42 p46_4_1 b46_4_1 = true := by decide +kernel


theorem ok46_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 4 (46-4) plan = true :=
  ⟨p46_4_1, h46_4_1⟩
def b46_5_1 : Box := Box.initial 46 5


def p46_5_1 : Plan := (.split (.split (.leaf (.leaf 510360961)) (.split (.leaf (.leaf 429207328)) (.leaf (.leaf 529818893)))) (.split (.leaf (.leaf 503542034)) (.leaf (.leaf 557390514))))

theorem h46_5_1 : Box.replay (testDisk 30) 46 5 41 p46_5_1 b46_5_1 = true := by decide +kernel


theorem ok46_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 5 (46-5) plan = true :=
  ⟨p46_5_1, h46_5_1⟩
def b46_6_1 : Box := Box.initial 46 6


def p46_6_1 : Plan := (.split (.leaf (.leaf 398284336)) (.split (.leaf (.leaf 475354555)) (.leaf (.leaf 513846495))))

theorem h46_6_1 : Box.replay (testDisk 30) 46 6 40 p46_6_1 b46_6_1 = true := by decide +kernel


theorem ok46_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 6 (46-6) plan = true :=
  ⟨p46_6_1, h46_6_1⟩
def b46_7_1 : Box := Box.initial 46 7


def p46_7_1 : Plan := (.leaf (.leaf 494022672))

theorem h46_7_1 : Box.replay (testDisk 30) 46 7 39 p46_7_1 b46_7_1 = true := by decide +kernel


theorem ok46_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 46 7 (46-7) plan = true :=
  ⟨p46_7_1, h46_7_1⟩
def b47_2_1 : Box := Box.initial 47 2


def p47_2_1 : Plan := (.split (.leaf (.split (.leaf 531067832) (.leaf 678841092))) (.leaf (.leaf 237727896)))

theorem h47_2_1 : Box.replay (testDisk 30) 47 2 45 p47_2_1 b47_2_1 = true := by decide +kernel


theorem ok47_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 2 (47-2) plan = true :=
  ⟨p47_2_1, h47_2_1⟩
def b47_3_1 : Box := Box.initial 47 3


def p47_3_1 : Plan := (.split (.split (.leaf (.leaf 567798100)) (.leaf (.leaf 540292260))) (.leaf (.leaf 291115907)))

theorem h47_3_1 : Box.replay (testDisk 30) 47 3 44 p47_3_1 b47_3_1 = true := by decide +kernel


theorem ok47_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 3 (47-3) plan = true :=
  ⟨p47_3_1, h47_3_1⟩
def b47_4_1 : Box := Box.initial 47 4


def p47_4_1 : Plan := (.split (.leaf (.leaf 272362544)) (.leaf (.leaf 519560883)))

theorem h47_4_1 : Box.replay (testDisk 30) 47 4 43 p47_4_1 b47_4_1 = true := by decide +kernel


theorem ok47_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 4 (47-4) plan = true :=
  ⟨p47_4_1, h47_4_1⟩
def b47_5_1 : Box := Box.initial 47 5


def p47_5_1 : Plan := (.split (.split (.leaf (.leaf 512890208)) (.leaf (.split (.leaf 285014771) (.leaf 497907829)))) (.split (.leaf (.leaf 506192715)) (.leaf (.leaf 559826560))))

theorem h47_5_1 : Box.replay (testDisk 30) 47 5 42 p47_5_1 b47_5_1 = true := by decide +kernel


theorem ok47_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 5 (47-5) plan = true :=
  ⟨p47_5_1, h47_5_1⟩
def b47_6_1 : Box := Box.initial 47 6


def p47_6_1 : Plan := (.split (.leaf (.leaf 419318824)) (.split (.leaf (.leaf 495328084)) (.leaf (.leaf 516878176))))

theorem h47_6_1 : Box.replay (testDisk 30) 47 6 41 p47_6_1 b47_6_1 = true := by decide +kernel


theorem ok47_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 6 (47-6) plan = true :=
  ⟨p47_6_1, h47_6_1⟩
def b47_7_1 : Box := Box.initial 47 7


def p47_7_1 : Plan := (.leaf (.leaf 497752912))

theorem h47_7_1 : Box.replay (testDisk 30) 47 7 40 p47_7_1 b47_7_1 = true := by decide +kernel


theorem ok47_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 47 7 (47-7) plan = true :=
  ⟨p47_7_1, h47_7_1⟩

end Borcea.DataRank.Replay
