import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b72_2_1 : Box := Box.initial 72 2


def p72_2_1 : Plan := (.split (.leaf (.leaf 558671834)) (.leaf (.leaf 281353408)))

theorem h72_2_1 : Box.replay (testDisk 30) 72 2 70 p72_2_1 b72_2_1 = true := by decide +kernel


theorem ok72_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 2 (72-2) plan = true :=
  ⟨p72_2_1, h72_2_1⟩
def b72_3_1 : Box := Box.initial 72 3


def p72_3_1 : Plan := (.split (.leaf (.split (.leaf 550910389) (.leaf 636945552))) (.leaf (.leaf 399953360)))

theorem h72_3_1 : Box.replay (testDisk 30) 72 3 69 p72_3_1 b72_3_1 = true := by decide +kernel


theorem ok72_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 3 (72-3) plan = true :=
  ⟨p72_3_1, h72_3_1⟩
def b72_4_1 : Box := Box.initial 72 4


def p72_4_1 : Plan := (.split (.leaf (.leaf 463264984)) (.leaf (.leaf 558522420)))

theorem h72_4_1 : Box.replay (testDisk 30) 72 4 68 p72_4_1 b72_4_1 = true := by decide +kernel


theorem ok72_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 4 (72-4) plan = true :=
  ⟨p72_4_1, h72_4_1⟩
def b72_5_1 : Box := Box.initial 72 5


def p72_5_1 : Plan := (.split (.leaf (.leaf 506839188)) (.leaf (.leaf 530905904)))

theorem h72_5_1 : Box.replay (testDisk 30) 72 5 67 p72_5_1 b72_5_1 = true := by decide +kernel


theorem ok72_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 5 (72-5) plan = true :=
  ⟨p72_5_1, h72_5_1⟩
def b72_6_1 : Box := Box.initial 72 6


def p72_6_1 : Plan := (.split (.leaf (.leaf 528991511)) (.leaf (.leaf 531197139)))

theorem h72_6_1 : Box.replay (testDisk 30) 72 6 66 p72_6_1 b72_6_1 = true := by decide +kernel


theorem ok72_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 6 (72-6) plan = true :=
  ⟨p72_6_1, h72_6_1⟩
def b72_7_1 : Box := Box.initial 72 7


def p72_7_1 : Plan := (.leaf (.leaf 556491546))

theorem h72_7_1 : Box.replay (testDisk 30) 72 7 65 p72_7_1 b72_7_1 = true := by decide +kernel


theorem ok72_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 72 7 (72-7) plan = true :=
  ⟨p72_7_1, h72_7_1⟩
def b73_2_1 : Box := Box.initial 73 2


def p73_2_1 : Plan := (.split (.leaf (.leaf 559296874)) (.leaf (.leaf 282450220)))

theorem h73_2_1 : Box.replay (testDisk 30) 73 2 71 p73_2_1 b73_2_1 = true := by decide +kernel


theorem ok73_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 2 (73-2) plan = true :=
  ⟨p73_2_1, h73_2_1⟩
def b73_3_1 : Box := Box.initial 73 3


def p73_3_1 : Plan := (.split (.leaf (.split (.leaf 552061498) (.leaf 637523296))) (.leaf (.leaf 402745257)))

theorem h73_3_1 : Box.replay (testDisk 30) 73 3 70 p73_3_1 b73_3_1 = true := by decide +kernel


theorem ok73_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 3 (73-3) plan = true :=
  ⟨p73_3_1, h73_3_1⟩
def b73_4_1 : Box := Box.initial 73 4


def p73_4_1 : Plan := (.split (.leaf (.leaf 467619544)) (.leaf (.leaf 559485015)))

theorem h73_4_1 : Box.replay (testDisk 30) 73 4 69 p73_4_1 b73_4_1 = true := by decide +kernel


theorem ok73_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 4 (73-4) plan = true :=
  ⟨p73_4_1, h73_4_1⟩
def b73_5_1 : Box := Box.initial 73 5


def p73_5_1 : Plan := (.split (.leaf (.leaf 508799568)) (.leaf (.leaf 532125481)))

theorem h73_5_1 : Box.replay (testDisk 30) 73 5 68 p73_5_1 b73_5_1 = true := by decide +kernel


theorem ok73_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 5 (73-5) plan = true :=
  ⟨p73_5_1, h73_5_1⟩
def b73_6_1 : Box := Box.initial 73 6


def p73_6_1 : Plan := (.leaf (.split (.split (.split (.split (.leaf 424417886) (.leaf 469029943)) (.leaf 502261837)) (.leaf 512798428)) (.leaf 533226304)))

theorem h73_6_1 : Box.replay (testDisk 30) 73 6 67 p73_6_1 b73_6_1 = true := by decide +kernel


theorem ok73_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 6 (73-6) plan = true :=
  ⟨p73_6_1, h73_6_1⟩
def b73_7_1 : Box := Box.initial 73 7


def p73_7_1 : Plan := (.leaf (.leaf 557963357))

theorem h73_7_1 : Box.replay (testDisk 30) 73 7 66 p73_7_1 b73_7_1 = true := by decide +kernel


theorem ok73_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 73 7 (73-7) plan = true :=
  ⟨p73_7_1, h73_7_1⟩
def b74_2_1 : Box := Box.initial 74 2


def p74_2_1 : Plan := (.split (.leaf (.leaf 560067836)) (.leaf (.leaf 283514904)))

theorem h74_2_1 : Box.replay (testDisk 30) 74 2 72 p74_2_1 b74_2_1 = true := by decide +kernel


theorem ok74_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 2 (74-2) plan = true :=
  ⟨p74_2_1, h74_2_1⟩
def b74_3_1 : Box := Box.initial 74 3


def p74_3_1 : Plan := (.split (.leaf (.split (.leaf 553046546) (.leaf 638083520))) (.leaf (.leaf 405113692)))

theorem h74_3_1 : Box.replay (testDisk 30) 74 3 71 p74_3_1 b74_3_1 = true := by decide +kernel


theorem ok74_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 3 (74-3) plan = true :=
  ⟨p74_3_1, h74_3_1⟩
def b74_4_1 : Box := Box.initial 74 4


def p74_4_1 : Plan := (.split (.leaf (.leaf 471331792)) (.leaf (.leaf 560424096)))

theorem h74_4_1 : Box.replay (testDisk 30) 74 4 70 p74_4_1 b74_4_1 = true := by decide +kernel


theorem ok74_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 4 (74-4) plan = true :=
  ⟨p74_4_1, h74_4_1⟩
def b74_5_1 : Box := Box.initial 74 5


def p74_5_1 : Plan := (.split (.leaf (.leaf 510859112)) (.leaf (.leaf 533317689)))

theorem h74_5_1 : Box.replay (testDisk 30) 74 5 69 p74_5_1 b74_5_1 = true := by decide +kernel


theorem ok74_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 5 (74-5) plan = true :=
  ⟨p74_5_1, h74_5_1⟩
def b74_6_1 : Box := Box.initial 74 6


def p74_6_1 : Plan := (.leaf (.split (.split (.leaf 437208585) (.leaf 514059091)) (.leaf 534109388)))

theorem h74_6_1 : Box.replay (testDisk 30) 74 6 68 p74_6_1 b74_6_1 = true := by decide +kernel


theorem ok74_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 6 (74-6) plan = true :=
  ⟨p74_6_1, h74_6_1⟩
def b74_7_1 : Box := Box.initial 74 7


def p74_7_1 : Plan := (.leaf (.leaf 559397916))

theorem h74_7_1 : Box.replay (testDisk 30) 74 7 67 p74_7_1 b74_7_1 = true := by decide +kernel


theorem ok74_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 74 7 (74-7) plan = true :=
  ⟨p74_7_1, h74_7_1⟩

end Borcea.DataRank.Replay
