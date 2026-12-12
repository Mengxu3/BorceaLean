import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b69_2_1 : Box := Box.initial 69 2


def p69_2_1 : Plan := (.split (.leaf (.leaf 556515342)) (.leaf (.leaf 277878066)))

theorem h69_2_1 : Box.replay (testDisk 30) 69 2 67 p69_2_1 b69_2_1 = true := by decide +kernel


theorem ok69_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 2 (69-2) plan = true :=
  ⟨p69_2_1, h69_2_1⟩
def b69_3_1 : Box := Box.initial 69 3


def p69_3_1 : Plan := (.split (.leaf (.split (.leaf 547690622) (.leaf 635121104))) (.leaf (.leaf 391756933)))

theorem h69_3_1 : Box.replay (testDisk 30) 69 3 66 p69_3_1 b69_3_1 = true := by decide +kernel


theorem ok69_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 3 (69-3) plan = true :=
  ⟨p69_3_1, h69_3_1⟩
def b69_4_1 : Box := Box.initial 69 4


def p69_4_1 : Plan := (.split (.leaf (.leaf 449770479)) (.leaf (.leaf 555467840)))

theorem h69_4_1 : Box.replay (testDisk 30) 69 4 65 p69_4_1 b69_4_1 = true := by decide +kernel


theorem ok69_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 4 (69-4) plan = true :=
  ⟨p69_4_1, h69_4_1⟩
def b69_5_1 : Box := Box.initial 69 5


def p69_5_1 : Plan := (.split (.leaf (.leaf 497916832)) (.leaf (.leaf 527204628)))

theorem h69_5_1 : Box.replay (testDisk 30) 69 5 64 p69_5_1 b69_5_1 = true := by decide +kernel


theorem ok69_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 5 (69-5) plan = true :=
  ⟨p69_5_1, h69_5_1⟩
def b69_6_1 : Box := Box.initial 69 6


def p69_6_1 : Plan := (.split (.leaf (.leaf 525461652)) (.leaf (.leaf 526777297)))

theorem h69_6_1 : Box.replay (testDisk 30) 69 6 63 p69_6_1 b69_6_1 = true := by decide +kernel


theorem ok69_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 6 (69-6) plan = true :=
  ⟨p69_6_1, h69_6_1⟩
def b69_7_1 : Box := Box.initial 69 7


def p69_7_1 : Plan := (.leaf (.leaf 551814140))

theorem h69_7_1 : Box.replay (testDisk 30) 69 7 62 p69_7_1 b69_7_1 = true := by decide +kernel


theorem ok69_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 69 7 (69-7) plan = true :=
  ⟨p69_7_1, h69_7_1⟩
def b70_2_1 : Box := Box.initial 70 2


def p70_2_1 : Plan := (.split (.leaf (.leaf 557198649)) (.leaf (.leaf 279070752)))

theorem h70_2_1 : Box.replay (testDisk 30) 70 2 68 p70_2_1 b70_2_1 = true := by decide +kernel


theorem ok70_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 2 (70-2) plan = true :=
  ⟨p70_2_1, h70_2_1⟩
def b70_3_1 : Box := Box.initial 70 3


def p70_3_1 : Plan := (.split (.leaf (.split (.leaf 548792716) (.leaf 635747200))) (.leaf (.leaf 394456867)))

theorem h70_3_1 : Box.replay (testDisk 30) 70 3 67 p70_3_1 b70_3_1 = true := by decide +kernel


theorem ok70_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 3 (70-3) plan = true :=
  ⟨p70_3_1, h70_3_1⟩
def b70_4_1 : Box := Box.initial 70 4


def p70_4_1 : Plan := (.split (.leaf (.leaf 454609988)) (.leaf (.leaf 556520736)))

theorem h70_4_1 : Box.replay (testDisk 30) 70 4 66 p70_4_1 b70_4_1 = true := by decide +kernel


theorem ok70_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 4 (70-4) plan = true :=
  ⟨p70_4_1, h70_4_1⟩
def b70_5_1 : Box := Box.initial 70 5


def p70_5_1 : Plan := (.split (.leaf (.leaf 502451934)) (.leaf (.leaf 528525036)))

theorem h70_5_1 : Box.replay (testDisk 30) 70 5 65 p70_5_1 b70_5_1 = true := by decide +kernel


theorem ok70_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 5 (70-5) plan = true :=
  ⟨p70_5_1, h70_5_1⟩
def b70_6_1 : Box := Box.initial 70 6


def p70_6_1 : Plan := (.split (.leaf (.leaf 526669378)) (.leaf (.leaf 528297158)))

theorem h70_6_1 : Box.replay (testDisk 30) 70 6 64 p70_6_1 b70_6_1 = true := by decide +kernel


theorem ok70_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 6 (70-6) plan = true :=
  ⟨p70_6_1, h70_6_1⟩
def b70_7_1 : Box := Box.initial 70 7


def p70_7_1 : Plan := (.leaf (.leaf 553403548))

theorem h70_7_1 : Box.replay (testDisk 30) 70 7 63 p70_7_1 b70_7_1 = true := by decide +kernel


theorem ok70_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 70 7 (70-7) plan = true :=
  ⟨p70_7_1, h70_7_1⟩
def b71_2_1 : Box := Box.initial 71 2


def p71_2_1 : Plan := (.split (.leaf (.leaf 558032474)) (.leaf (.leaf 280229128)))

theorem h71_2_1 : Box.replay (testDisk 30) 71 2 69 p71_2_1 b71_2_1 = true := by decide +kernel


theorem ok71_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 2 (71-2) plan = true :=
  ⟨p71_2_1, h71_2_1⟩
def b71_3_1 : Box := Box.initial 71 3


def p71_3_1 : Plan := (.split (.leaf (.split (.leaf 549866376) (.leaf 636354048))) (.leaf (.leaf 397426308)))

theorem h71_3_1 : Box.replay (testDisk 30) 71 3 68 p71_3_1 b71_3_1 = true := by decide +kernel


theorem ok71_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 3 (71-3) plan = true :=
  ⟨p71_3_1, h71_3_1⟩
def b71_4_1 : Box := Box.initial 71 4


def p71_4_1 : Plan := (.split (.leaf (.leaf 459280932)) (.leaf (.leaf 557533634)))

theorem h71_4_1 : Box.replay (testDisk 30) 71 4 67 p71_4_1 b71_4_1 = true := by decide +kernel


theorem ok71_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 4 (71-4) plan = true :=
  ⟨p71_4_1, h71_4_1⟩
def b71_5_1 : Box := Box.initial 71 5


def p71_5_1 : Plan := (.split (.leaf (.leaf 504673827)) (.leaf (.leaf 529810152)))

theorem h71_5_1 : Box.replay (testDisk 30) 71 5 66 p71_5_1 b71_5_1 = true := by decide +kernel


theorem ok71_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 5 (71-5) plan = true :=
  ⟨p71_5_1, h71_5_1⟩
def b71_6_1 : Box := Box.initial 71 6


def p71_6_1 : Plan := (.split (.leaf (.leaf 527844440)) (.leaf (.leaf 529751174)))

theorem h71_6_1 : Box.replay (testDisk 30) 71 6 65 p71_6_1 b71_6_1 = true := by decide +kernel


theorem ok71_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 6 (71-6) plan = true :=
  ⟨p71_6_1, h71_6_1⟩
def b71_7_1 : Box := Box.initial 71 7


def p71_7_1 : Plan := (.leaf (.leaf 554982324))

theorem h71_7_1 : Box.replay (testDisk 30) 71 7 64 p71_7_1 b71_7_1 = true := by decide +kernel


theorem ok71_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 71 7 (71-7) plan = true :=
  ⟨p71_7_1, h71_7_1⟩

end Borcea.DataRank.Replay
