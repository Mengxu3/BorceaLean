import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b60_2_1 : Box := Box.initial 60 2


def p60_2_1 : Plan := (.split (.leaf (.split (.leaf 548515719) (.leaf 683883456))) (.leaf (.leaf 265312832)))

theorem h60_2_1 : Box.replay (testDisk 30) 60 2 58 p60_2_1 b60_2_1 = true := by decide +kernel


theorem ok60_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 2 (60-2) plan = true :=
  ⟨p60_2_1, h60_2_1⟩
def b60_3_1 : Box := Box.initial 60 3


def p60_3_1 : Plan := (.split (.leaf (.split (.split (.leaf 535266006) (.leaf 586647900)) (.split (.leaf 628582688) (.split (.leaf 664197723) (.leaf 680532362))))) (.leaf (.leaf 361130332)))

theorem h60_3_1 : Box.replay (testDisk 30) 60 3 57 p60_3_1 b60_3_1 = true := by decide +kernel


theorem ok60_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 3 (60-3) plan = true :=
  ⟨p60_3_1, h60_3_1⟩
def b60_4_1 : Box := Box.initial 60 4


def p60_4_1 : Plan := (.split (.leaf (.leaf 398620111)) (.leaf (.leaf 544435666)))

theorem h60_4_1 : Box.replay (testDisk 30) 60 4 56 p60_4_1 b60_4_1 = true := by decide +kernel


theorem ok60_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 4 (60-4) plan = true :=
  ⟨p60_4_1, h60_4_1⟩
def b60_5_1 : Box := Box.initial 60 5


def p60_5_1 : Plan := (.split (.leaf (.leaf 398530078)) (.leaf (.leaf 513325374)))

theorem h60_5_1 : Box.replay (testDisk 30) 60 5 55 p60_5_1 b60_5_1 = true := by decide +kernel


theorem ok60_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 5 (60-5) plan = true :=
  ⟨p60_5_1, h60_5_1⟩
def b60_6_1 : Box := Box.initial 60 6


def p60_6_1 : Plan := (.split (.leaf (.leaf 512762118)) (.leaf (.leaf 511032518)))

theorem h60_6_1 : Box.replay (testDisk 30) 60 6 54 p60_6_1 b60_6_1 = true := by decide +kernel


theorem ok60_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 6 (60-6) plan = true :=
  ⟨p60_6_1, h60_6_1⟩
def b60_7_1 : Box := Box.initial 60 7


def p60_7_1 : Plan := (.leaf (.leaf 534664064))

theorem h60_7_1 : Box.replay (testDisk 30) 60 7 53 p60_7_1 b60_7_1 = true := by decide +kernel


theorem ok60_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 60 7 (60-7) plan = true :=
  ⟨p60_7_1, h60_7_1⟩
def b61_2_1 : Box := Box.initial 61 2


def p61_2_1 : Plan := (.split (.leaf (.leaf 549634806)) (.leaf (.leaf 266895252)))

theorem h61_2_1 : Box.replay (testDisk 30) 61 2 59 p61_2_1 b61_2_1 = true := by decide +kernel


theorem ok61_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 2 (61-2) plan = true :=
  ⟨p61_2_1, h61_2_1⟩
def b61_3_1 : Box := Box.initial 61 3


def p61_3_1 : Plan := (.split (.leaf (.split (.split (.leaf 536902382) (.leaf 587784200)) (.split (.leaf 629403216) (.split (.leaf 664822724) (.leaf 681087972))))) (.leaf (.leaf 365276564)))

theorem h61_3_1 : Box.replay (testDisk 30) 61 3 58 p61_3_1 b61_3_1 = true := by decide +kernel


theorem ok61_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 3 (61-3) plan = true :=
  ⟨p61_3_1, h61_3_1⟩
def b61_4_1 : Box := Box.initial 61 4


def p61_4_1 : Plan := (.split (.leaf (.leaf 405493088)) (.leaf (.leaf 545823279)))

theorem h61_4_1 : Box.replay (testDisk 30) 61 4 57 p61_4_1 b61_4_1 = true := by decide +kernel


theorem ok61_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 4 (61-4) plan = true :=
  ⟨p61_4_1, h61_4_1⟩
def b61_5_1 : Box := Box.initial 61 5


def p61_5_1 : Plan := (.split (.leaf (.leaf 410054832)) (.leaf (.leaf 515035860)))

theorem h61_5_1 : Box.replay (testDisk 30) 61 5 56 p61_5_1 b61_5_1 = true := by decide +kernel


theorem ok61_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 5 (61-5) plan = true :=
  ⟨p61_5_1, h61_5_1⟩
def b61_6_1 : Box := Box.initial 61 6


def p61_6_1 : Plan := (.split (.leaf (.leaf 514318455)) (.leaf (.leaf 513132710)))

theorem h61_6_1 : Box.replay (testDisk 30) 61 6 55 p61_6_1 b61_6_1 = true := by decide +kernel


theorem ok61_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 6 (61-6) plan = true :=
  ⟨p61_6_1, h61_6_1⟩
def b61_7_1 : Box := Box.initial 61 7


def p61_7_1 : Plan := (.leaf (.leaf 536781132))

theorem h61_7_1 : Box.replay (testDisk 30) 61 7 54 p61_7_1 b61_7_1 = true := by decide +kernel


theorem ok61_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 61 7 (61-7) plan = true :=
  ⟨p61_7_1, h61_7_1⟩
def b62_2_1 : Box := Box.initial 62 2


def p62_2_1 : Plan := (.split (.leaf (.leaf 550519886)) (.leaf (.leaf 268423984)))

theorem h62_2_1 : Box.replay (testDisk 30) 62 2 60 p62_2_1 b62_2_1 = true := by decide +kernel


theorem ok62_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 2 (62-2) plan = true :=
  ⟨p62_2_1, h62_2_1⟩
def b62_3_1 : Box := Box.initial 62 3


def p62_3_1 : Plan := (.split (.leaf (.split (.split (.leaf 538483444) (.leaf 588886924)) (.split (.leaf 630195456) (.leaf 665427992)))) (.leaf (.leaf 368853616)))

theorem h62_3_1 : Box.replay (testDisk 30) 62 3 59 p62_3_1 b62_3_1 = true := by decide +kernel


theorem ok62_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 3 (62-3) plan = true :=
  ⟨p62_3_1, h62_3_1⟩
def b62_4_1 : Box := Box.initial 62 4


def p62_4_1 : Plan := (.split (.leaf (.leaf 411425756)) (.leaf (.leaf 547164824)))

theorem h62_4_1 : Box.replay (testDisk 30) 62 4 58 p62_4_1 b62_4_1 = true := by decide +kernel


theorem ok62_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 4 (62-4) plan = true :=
  ⟨p62_4_1, h62_4_1⟩
def b62_5_1 : Box := Box.initial 62 5


def p62_5_1 : Plan := (.split (.leaf (.leaf 420000838)) (.leaf (.leaf 516870156)))

theorem h62_5_1 : Box.replay (testDisk 30) 62 5 57 p62_5_1 b62_5_1 = true := by decide +kernel


theorem ok62_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 5 (62-5) plan = true :=
  ⟨p62_5_1, h62_5_1⟩
def b62_6_1 : Box := Box.initial 62 6


def p62_6_1 : Plan := (.split (.leaf (.leaf 515830304)) (.leaf (.leaf 515012672)))

theorem h62_6_1 : Box.replay (testDisk 30) 62 6 56 p62_6_1 b62_6_1 = true := by decide +kernel


theorem ok62_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 6 (62-6) plan = true :=
  ⟨p62_6_1, h62_6_1⟩
def b62_7_1 : Box := Box.initial 62 7


def p62_7_1 : Plan := (.leaf (.leaf 538802871))

theorem h62_7_1 : Box.replay (testDisk 30) 62 7 55 p62_7_1 b62_7_1 = true := by decide +kernel


theorem ok62_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 62 7 (62-7) plan = true :=
  ⟨p62_7_1, h62_7_1⟩

end Borcea.DataRank.Replay
