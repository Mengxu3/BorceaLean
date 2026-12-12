import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b63_2_1 : Box := Box.initial 63 2


def p63_2_1 : Plan := (.split (.leaf (.leaf 551571412)) (.leaf (.leaf 269906772)))

theorem h63_2_1 : Box.replay (testDisk 30) 63 2 61 p63_2_1 b63_2_1 = true := by decide +kernel


theorem ok63_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 2 (63-2) plan = true :=
  ⟨p63_2_1, h63_2_1⟩
def b63_3_1 : Box := Box.initial 63 3


def p63_3_1 : Plan := (.split (.leaf (.split (.split (.leaf 539855270) (.leaf 589954444)) (.split (.leaf 630964768) (.leaf 666013864)))) (.leaf (.leaf 372714904)))

theorem h63_3_1 : Box.replay (testDisk 30) 63 3 60 p63_3_1 b63_3_1 = true := by decide +kernel


theorem ok63_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 3 (63-3) plan = true :=
  ⟨p63_3_1, h63_3_1⟩
def b63_4_1 : Box := Box.initial 63 4


def p63_4_1 : Plan := (.split (.leaf (.leaf 417760257)) (.leaf (.leaf 548621892)))

theorem h63_4_1 : Box.replay (testDisk 30) 63 4 59 p63_4_1 b63_4_1 = true := by decide +kernel


theorem ok63_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 4 (63-4) plan = true :=
  ⟨p63_4_1, h63_4_1⟩
def b63_5_1 : Box := Box.initial 63 5


def p63_5_1 : Plan := (.split (.leaf (.leaf 429503448)) (.leaf (.leaf 518476036)))

theorem h63_5_1 : Box.replay (testDisk 30) 63 5 58 p63_5_1 b63_5_1 = true := by decide +kernel


theorem ok63_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 5 (63-5) plan = true :=
  ⟨p63_5_1, h63_5_1⟩
def b63_6_1 : Box := Box.initial 63 6


def p63_6_1 : Plan := (.split (.leaf (.leaf 517296070)) (.leaf (.leaf 516840488)))

theorem h63_6_1 : Box.replay (testDisk 30) 63 6 57 p63_6_1 b63_6_1 = true := by decide +kernel


theorem ok63_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 6 (63-6) plan = true :=
  ⟨p63_6_1, h63_6_1⟩
def b63_7_1 : Box := Box.initial 63 7


def p63_7_1 : Plan := (.leaf (.leaf 540768104))

theorem h63_7_1 : Box.replay (testDisk 30) 63 7 56 p63_7_1 b63_7_1 = true := by decide +kernel


theorem ok63_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 63 7 (63-7) plan = true :=
  ⟨p63_7_1, h63_7_1⟩
def b64_2_1 : Box := Box.initial 64 2


def p64_2_1 : Plan := (.split (.leaf (.leaf 552396333)) (.leaf (.leaf 271342784)))

theorem h64_2_1 : Box.replay (testDisk 30) 64 2 62 p64_2_1 b64_2_1 = true := by decide +kernel


theorem ok64_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 2 (64-2) plan = true :=
  ⟨p64_2_1, h64_2_1⟩
def b64_3_1 : Box := Box.initial 64 3


def p64_3_1 : Plan := (.split (.leaf (.split (.leaf 541184552) (.split (.leaf 631711936) (.leaf 666580669)))) (.leaf (.leaf 376035733)))

theorem h64_3_1 : Box.replay (testDisk 30) 64 3 61 p64_3_1 b64_3_1 = true := by decide +kernel


theorem ok64_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 3 (64-3) plan = true :=
  ⟨p64_3_1, h64_3_1⟩
def b64_4_1 : Box := Box.initial 64 4


def p64_4_1 : Plan := (.split (.leaf (.leaf 423837656)) (.leaf (.leaf 549882399)))

theorem h64_4_1 : Box.replay (testDisk 30) 64 4 60 p64_4_1 b64_4_1 = true := by decide +kernel


theorem ok64_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 4 (64-4) plan = true :=
  ⟨p64_4_1, h64_4_1⟩
def b64_5_1 : Box := Box.initial 64 5


def p64_5_1 : Plan := (.split (.leaf (.leaf 438575016)) (.leaf (.leaf 520036038)))

theorem h64_5_1 : Box.replay (testDisk 30) 64 5 59 p64_5_1 b64_5_1 = true := by decide +kernel


theorem ok64_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 5 (64-5) plan = true :=
  ⟨p64_5_1, h64_5_1⟩
def b64_6_1 : Box := Box.initial 64 6


def p64_6_1 : Plan := (.split (.leaf (.leaf 518722292)) (.leaf (.leaf 518619784)))

theorem h64_6_1 : Box.replay (testDisk 30) 64 6 58 p64_6_1 b64_6_1 = true := by decide +kernel


theorem ok64_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 6 (64-6) plan = true :=
  ⟨p64_6_1, h64_6_1⟩
def b64_7_1 : Box := Box.initial 64 7


def p64_7_1 : Plan := (.leaf (.leaf 542887900))

theorem h64_7_1 : Box.replay (testDisk 30) 64 7 57 p64_7_1 b64_7_1 = true := by decide +kernel


theorem ok64_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 64 7 (64-7) plan = true :=
  ⟨p64_7_1, h64_7_1⟩
def b65_2_1 : Box := Box.initial 65 2


def p65_2_1 : Plan := (.split (.leaf (.leaf 553383512)) (.leaf (.leaf 272730994)))

theorem h65_2_1 : Box.replay (testDisk 30) 65 2 63 p65_2_1 b65_2_1 = true := by decide +kernel


theorem ok65_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 2 (65-2) plan = true :=
  ⟨p65_2_1, h65_2_1⟩
def b65_3_1 : Box := Box.initial 65 3


def p65_3_1 : Plan := (.split (.leaf (.split (.leaf 542625872) (.leaf 632433232))) (.leaf (.leaf 379242042)))

theorem h65_3_1 : Box.replay (testDisk 30) 65 3 62 p65_3_1 b65_3_1 = true := by decide +kernel


theorem ok65_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 3 (65-3) plan = true :=
  ⟨p65_3_1, h65_3_1⟩
def b65_4_1 : Box := Box.initial 65 4


def p65_4_1 : Plan := (.split (.leaf (.leaf 429676573)) (.leaf (.leaf 551103286)))

theorem h65_4_1 : Box.replay (testDisk 30) 65 4 61 p65_4_1 b65_4_1 = true := by decide +kernel


theorem ok65_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 4 (65-4) plan = true :=
  ⟨p65_4_1, h65_4_1⟩
def b65_5_1 : Box := Box.initial 65 5


def p65_5_1 : Plan := (.split (.leaf (.leaf 448179198)) (.leaf (.leaf 521552656)))

theorem h65_5_1 : Box.replay (testDisk 30) 65 5 60 p65_5_1 b65_5_1 = true := by decide +kernel


theorem ok65_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 5 (65-5) plan = true :=
  ⟨p65_5_1, h65_5_1⟩
def b65_6_1 : Box := Box.initial 65 6


def p65_6_1 : Plan := (.split (.leaf (.leaf 520108805)) (.leaf (.leaf 520508980)))

theorem h65_6_1 : Box.replay (testDisk 30) 65 6 59 p65_6_1 b65_6_1 = true := by decide +kernel


theorem ok65_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 6 (65-6) plan = true :=
  ⟨p65_6_1, h65_6_1⟩
def b65_7_1 : Box := Box.initial 65 7


def p65_7_1 : Plan := (.leaf (.leaf 544743136))

theorem h65_7_1 : Box.replay (testDisk 30) 65 7 58 p65_7_1 b65_7_1 = true := by decide +kernel


theorem ok65_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 65 7 (65-7) plan = true :=
  ⟨p65_7_1, h65_7_1⟩

end Borcea.DataRank.Replay
