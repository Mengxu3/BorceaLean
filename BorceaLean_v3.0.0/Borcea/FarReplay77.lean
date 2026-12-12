import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b75_2_1 : Box := Box.initial 75 2


def p75_2_1 : Plan := (.split (.leaf (.leaf 560656288)) (.leaf (.leaf 284552102)))

theorem h75_2_1 : Box.replay (testDisk 30) 75 2 73 p75_2_1 b75_2_1 = true := by decide +kernel


theorem ok75_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 2 (75-2) plan = true :=
  ⟨p75_2_1, h75_2_1⟩
def b75_3_1 : Box := Box.initial 75 3


def p75_3_1 : Plan := (.split (.leaf (.split (.leaf 554007368) (.leaf 638627872))) (.leaf (.leaf 407416095)))

theorem h75_3_1 : Box.replay (testDisk 30) 75 3 72 p75_3_1 b75_3_1 = true := by decide +kernel


theorem ok75_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 3 (75-3) plan = true :=
  ⟨p75_3_1, h75_3_1⟩
def b75_4_1 : Box := Box.initial 75 4


def p75_4_1 : Plan := (.split (.leaf (.leaf 475406948)) (.leaf (.leaf 561339991)))

theorem h75_4_1 : Box.replay (testDisk 30) 75 4 71 p75_4_1 b75_4_1 = true := by decide +kernel


theorem ok75_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 4 (75-4) plan = true :=
  ⟨p75_4_1, h75_4_1⟩
def b75_5_1 : Box := Box.initial 75 5


def p75_5_1 : Plan := (.split (.leaf (.leaf 512856210)) (.leaf (.leaf 534478138)))

theorem h75_5_1 : Box.replay (testDisk 30) 75 5 70 p75_5_1 b75_5_1 = true := by decide +kernel


theorem ok75_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 5 (75-5) plan = true :=
  ⟨p75_5_1, h75_5_1⟩
def b75_6_1 : Box := Box.initial 75 6


def p75_6_1 : Plan := (.leaf (.split (.leaf 449434949) (.leaf 535141812)))

theorem h75_6_1 : Box.replay (testDisk 30) 75 6 69 p75_6_1 b75_6_1 = true := by decide +kernel


theorem ok75_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 6 (75-6) plan = true :=
  ⟨p75_6_1, h75_6_1⟩
def b75_7_1 : Box := Box.initial 75 7


def p75_7_1 : Plan := (.leaf (.leaf 602337363))

theorem h75_7_1 : Box.replay (testDisk 30) 75 7 68 p75_7_1 b75_7_1 = true := by decide +kernel


theorem ok75_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 75 7 (75-7) plan = true :=
  ⟨p75_7_1, h75_7_1⟩
def b76_2_1 : Box := Box.initial 76 2


def p76_2_1 : Plan := (.split (.leaf (.leaf 561229255)) (.leaf (.leaf 285555652)))

theorem h76_2_1 : Box.replay (testDisk 30) 76 2 74 p76_2_1 b76_2_1 = true := by decide +kernel


theorem ok76_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 2 (76-2) plan = true :=
  ⟨p76_2_1, h76_2_1⟩
def b76_3_1 : Box := Box.initial 76 3


def p76_3_1 : Plan := (.split (.leaf (.leaf 555073785)) (.leaf (.leaf 409971008)))

theorem h76_3_1 : Box.replay (testDisk 30) 76 3 73 p76_3_1 b76_3_1 = true := by decide +kernel


theorem ok76_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 3 (76-3) plan = true :=
  ⟨p76_3_1, h76_3_1⟩
def b76_4_1 : Box := Box.initial 76 4


def p76_4_1 : Plan := (.split (.leaf (.leaf 478867565)) (.leaf (.leaf 562095083)))

theorem h76_4_1 : Box.replay (testDisk 30) 76 4 72 p76_4_1 b76_4_1 = true := by decide +kernel


theorem ok76_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 4 (76-4) plan = true :=
  ⟨p76_4_1, h76_4_1⟩
def b76_5_1 : Box := Box.initial 76 5


def p76_5_1 : Plan := (.split (.leaf (.leaf 514796214)) (.leaf (.leaf 535461504)))

theorem h76_5_1 : Box.replay (testDisk 30) 76 5 71 p76_5_1 b76_5_1 = true := by decide +kernel


theorem ok76_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 5 (76-5) plan = true :=
  ⟨p76_5_1, h76_5_1⟩
def b76_6_1 : Box := Box.initial 76 6


def p76_6_1 : Plan := (.leaf (.split (.leaf 461133726) (.leaf 536148736)))

theorem h76_6_1 : Box.replay (testDisk 30) 76 6 70 p76_6_1 b76_6_1 = true := by decide +kernel


theorem ok76_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 6 (76-6) plan = true :=
  ⟨p76_6_1, h76_6_1⟩
def b76_7_1 : Box := Box.initial 76 7


def p76_7_1 : Plan := (.leaf (.leaf 644201546))

theorem h76_7_1 : Box.replay (testDisk 30) 76 7 69 p76_7_1 b76_7_1 = true := by decide +kernel


theorem ok76_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 76 7 (76-7) plan = true :=
  ⟨p76_7_1, h76_7_1⟩
def b77_2_1 : Box := Box.initial 77 2


def p77_2_1 : Plan := (.split (.leaf (.leaf 561942032)) (.leaf (.leaf 286539838)))

theorem h77_2_1 : Box.replay (testDisk 30) 77 2 75 p77_2_1 b77_2_1 = true := by decide +kernel


theorem ok77_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 2 (77-2) plan = true :=
  ⟨p77_2_1, h77_2_1⟩
def b77_3_1 : Box := Box.initial 77 3


def p77_3_1 : Plan := (.split (.leaf (.leaf 555984376)) (.leaf (.leaf 412136434)))

theorem h77_3_1 : Box.replay (testDisk 30) 77 3 74 p77_3_1 b77_3_1 = true := by decide +kernel


theorem ok77_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 3 (77-3) plan = true :=
  ⟨p77_3_1, h77_3_1⟩
def b77_4_1 : Box := Box.initial 77 4


def p77_4_1 : Plan := (.split (.leaf (.leaf 482684420)) (.leaf (.leaf 562955744)))

theorem h77_4_1 : Box.replay (testDisk 30) 77 4 73 p77_4_1 b77_4_1 = true := by decide +kernel


theorem ok77_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 4 (77-4) plan = true :=
  ⟨p77_4_1, h77_4_1⟩
def b77_5_1 : Box := Box.initial 77 5


def p77_5_1 : Plan := (.split (.leaf (.leaf 516550175)) (.leaf (.leaf 536568768)))

theorem h77_5_1 : Box.replay (testDisk 30) 77 5 72 p77_5_1 b77_5_1 = true := by decide +kernel


theorem ok77_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 5 (77-5) plan = true :=
  ⟨p77_5_1, h77_5_1⟩
def b77_6_1 : Box := Box.initial 77 6


def p77_6_1 : Plan := (.leaf (.leaf 472320936))

theorem h77_6_1 : Box.replay (testDisk 30) 77 6 71 p77_6_1 b77_6_1 = true := by decide +kernel


theorem ok77_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 6 (77-6) plan = true :=
  ⟨p77_6_1, h77_6_1⟩
def b77_7_1 : Box := Box.initial 77 7


def p77_7_1 : Plan := (.leaf (.leaf 680601702))

theorem h77_7_1 : Box.replay (testDisk 30) 77 7 70 p77_7_1 b77_7_1 = true := by decide +kernel


theorem ok77_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 77 7 (77-7) plan = true :=
  ⟨p77_7_1, h77_7_1⟩

end Borcea.DataRank.Replay
