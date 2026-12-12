import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b78_2_1 : Box := Box.initial 78 2


def p78_2_1 : Plan := (.split (.leaf (.leaf 562480256)) (.leaf (.leaf 287494624)))

theorem h78_2_1 : Box.replay (testDisk 30) 78 2 76 p78_2_1 b78_2_1 = true := by decide +kernel


theorem ok78_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 2 (78-2) plan = true :=
  ⟨p78_2_1, h78_2_1⟩
def b78_3_1 : Box := Box.initial 78 3


def p78_3_1 : Plan := (.split (.leaf (.leaf 556867167)) (.leaf (.leaf 414240868)))

theorem h78_3_1 : Box.replay (testDisk 30) 78 3 75 p78_3_1 b78_3_1 = true := by decide +kernel


theorem ok78_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 3 (78-3) plan = true :=
  ⟨p78_3_1, h78_3_1⟩
def b78_4_1 : Box := Box.initial 78 4


def p78_4_1 : Plan := (.split (.leaf (.leaf 486382262)) (.leaf (.leaf 563798093)))

theorem h78_4_1 : Box.replay (testDisk 30) 78 4 74 p78_4_1 b78_4_1 = true := by decide +kernel


theorem ok78_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 4 (78-4) plan = true :=
  ⟨p78_4_1, h78_4_1⟩
def b78_5_1 : Box := Box.initial 78 5


def p78_5_1 : Plan := (.split (.leaf (.leaf 518399308)) (.leaf (.leaf 537647616)))

theorem h78_5_1 : Box.replay (testDisk 30) 78 5 73 p78_5_1 b78_5_1 = true := by decide +kernel


theorem ok78_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 5 (78-5) plan = true :=
  ⟨p78_5_1, h78_5_1⟩
def b78_6_1 : Box := Box.initial 78 6


def p78_6_1 : Plan := (.leaf (.leaf 483041892))

theorem h78_6_1 : Box.replay (testDisk 30) 78 6 72 p78_6_1 b78_6_1 = true := by decide +kernel


theorem ok78_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 6 (78-6) plan = true :=
  ⟨p78_6_1, h78_6_1⟩
def b78_7_1 : Box := Box.initial 78 7


def p78_7_1 : Plan := (.leaf (.leaf 712722284))

theorem h78_7_1 : Box.replay (testDisk 30) 78 7 71 p78_7_1 b78_7_1 = true := by decide +kernel


theorem ok78_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 78 7 (78-7) plan = true :=
  ⟨p78_7_1, h78_7_1⟩
def b79_2_1 : Box := Box.initial 79 2


def p79_2_1 : Plan := (.split (.leaf (.leaf 563006508)) (.leaf (.leaf 288425894)))

theorem h79_2_1 : Box.replay (testDisk 30) 79 2 77 p79_2_1 b79_2_1 = true := by decide +kernel


theorem ok79_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 2 (79-2) plan = true :=
  ⟨p79_2_1, h79_2_1⟩
def b79_3_1 : Box := Box.initial 79 3


def p79_3_1 : Plan := (.split (.leaf (.leaf 557731124)) (.leaf (.leaf 416594666)))

theorem h79_3_1 : Box.replay (testDisk 30) 79 3 76 p79_3_1 b79_3_1 = true := by decide +kernel


theorem ok79_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 3 (79-3) plan = true :=
  ⟨p79_3_1, h79_3_1⟩
def b79_4_1 : Box := Box.initial 79 4


def p79_4_1 : Plan := (.split (.leaf (.leaf 489506748)) (.leaf (.leaf 564619794)))

theorem h79_4_1 : Box.replay (testDisk 30) 79 4 75 p79_4_1 b79_4_1 = true := by decide +kernel


theorem ok79_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 4 (79-4) plan = true :=
  ⟨p79_4_1, h79_4_1⟩
def b79_5_1 : Box := Box.initial 79 5


def p79_5_1 : Plan := (.split (.leaf (.leaf 520210799)) (.leaf (.leaf 538558460)))

theorem h79_5_1 : Box.replay (testDisk 30) 79 5 74 p79_5_1 b79_5_1 = true := by decide +kernel


theorem ok79_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 5 (79-5) plan = true :=
  ⟨p79_5_1, h79_5_1⟩
def b79_6_1 : Box := Box.initial 79 6


def p79_6_1 : Plan := (.leaf (.leaf 493302392))

theorem h79_6_1 : Box.replay (testDisk 30) 79 6 73 p79_6_1 b79_6_1 = true := by decide +kernel


theorem ok79_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 6 (79-6) plan = true :=
  ⟨p79_6_1, h79_6_1⟩
def b79_7_1 : Box := Box.initial 79 7


def p79_7_1 : Plan := (.leaf (.leaf 741333415))

theorem h79_7_1 : Box.replay (testDisk 30) 79 7 72 p79_7_1 b79_7_1 = true := by decide +kernel


theorem ok79_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 79 7 (79-7) plan = true :=
  ⟨p79_7_1, h79_7_1⟩

end Borcea.DataRank.Replay
