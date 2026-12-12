import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b51_2_1 : Box := Box.initial 51 2


def p51_2_1 : Plan := (.split (.leaf (.split (.leaf 537615338) (.leaf 680753920))) (.leaf (.leaf 247877155)))

theorem h51_2_1 : Box.replay (testDisk 30) 51 2 49 p51_2_1 b51_2_1 = true := by decide +kernel


theorem ok51_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 2 (51-2) plan = true :=
  ⟨p51_2_1, h51_2_1⟩
def b51_3_1 : Box := Box.initial 51 3


def p51_3_1 : Plan := (.split (.split (.leaf (.leaf 574656960)) (.leaf (.leaf 547494718))) (.leaf (.leaf 317355620)))

theorem h51_3_1 : Box.replay (testDisk 30) 51 3 48 p51_3_1 b51_3_1 = true := by decide +kernel


theorem ok51_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 3 (51-3) plan = true :=
  ⟨p51_3_1, h51_3_1⟩
def b51_4_1 : Box := Box.initial 51 4


def p51_4_1 : Plan := (.split (.leaf (.leaf 321211370)) (.leaf (.leaf 528829880)))

theorem h51_4_1 : Box.replay (testDisk 30) 51 4 47 p51_4_1 b51_4_1 = true := by decide +kernel


theorem ok51_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 4 (51-4) plan = true :=
  ⟨p51_4_1, h51_4_1⟩
def b51_5_1 : Box := Box.initial 51 5


def p51_5_1 : Plan := (.split (.leaf (.split (.leaf 270034546) (.leaf 500913163))) (.leaf (.split (.split (.leaf 474729040) (.leaf 535618445)) (.split (.leaf 571934764) (.leaf 604779296)))))

theorem h51_5_1 : Box.replay (testDisk 30) 51 5 46 p51_5_1 b51_5_1 = true := by decide +kernel


theorem ok51_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 5 (51-5) plan = true :=
  ⟨p51_5_1, h51_5_1⟩
def b51_6_1 : Box := Box.initial 51 6


def p51_6_1 : Plan := (.split (.leaf (.leaf 486953400)) (.leaf (.split (.split (.leaf 437085256) (.leaf 523284004)) (.split (.leaf 554617666) (.leaf 583752648)))))

theorem h51_6_1 : Box.replay (testDisk 30) 51 6 45 p51_6_1 b51_6_1 = true := by decide +kernel


theorem ok51_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 6 (51-6) plan = true :=
  ⟨p51_6_1, h51_6_1⟩
def b51_7_1 : Box := Box.initial 51 7


def p51_7_1 : Plan := (.leaf (.leaf 511116672))

theorem h51_7_1 : Box.replay (testDisk 30) 51 7 44 p51_7_1 b51_7_1 = true := by decide +kernel


theorem ok51_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 51 7 (51-7) plan = true :=
  ⟨p51_7_1, h51_7_1⟩
def b52_2_1 : Box := Box.initial 52 2


def p52_2_1 : Plan := (.split (.leaf (.split (.leaf 538912948) (.leaf 681094043))) (.leaf (.leaf 250085798)))

theorem h52_2_1 : Box.replay (testDisk 30) 52 2 50 p52_2_1 b52_2_1 = true := by decide +kernel


theorem ok52_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 2 (52-2) plan = true :=
  ⟨p52_2_1, h52_2_1⟩
def b52_3_1 : Box := Box.initial 52 3


def p52_3_1 : Plan := (.split (.split (.leaf (.leaf 576210361)) (.leaf (.leaf 549172156))) (.leaf (.leaf 323317888)))

theorem h52_3_1 : Box.replay (testDisk 30) 52 3 49 p52_3_1 b52_3_1 = true := by decide +kernel


theorem ok52_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 3 (52-3) plan = true :=
  ⟨p52_3_1, h52_3_1⟩
def b52_4_1 : Box := Box.initial 52 4


def p52_4_1 : Plan := (.split (.leaf (.leaf 331662998)) (.leaf (.leaf 530774433)))

theorem h52_4_1 : Box.replay (testDisk 30) 52 4 48 p52_4_1 b52_4_1 = true := by decide +kernel


theorem ok52_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 4 (52-4) plan = true :=
  ⟨p52_4_1, h52_4_1⟩
def b52_5_1 : Box := Box.initial 52 5


def p52_5_1 : Plan := (.split (.leaf (.leaf 288414926)) (.leaf (.split (.split (.leaf 487375133) (.leaf 537287871)) (.split (.leaf 573247409) (.leaf 605513636)))))

theorem h52_5_1 : Box.replay (testDisk 30) 52 5 47 p52_5_1 b52_5_1 = true := by decide +kernel


theorem ok52_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 5 (52-5) plan = true :=
  ⟨p52_5_1, h52_5_1⟩
def b52_6_1 : Box := Box.initial 52 6


def p52_6_1 : Plan := (.split (.leaf (.leaf 497735715)) (.leaf (.split (.leaf 457411628) (.leaf 556000330))))

theorem h52_6_1 : Box.replay (testDisk 30) 52 6 46 p52_6_1 b52_6_1 = true := by decide +kernel


theorem ok52_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 6 (52-6) plan = true :=
  ⟨p52_6_1, h52_6_1⟩
def b52_7_1 : Box := Box.initial 52 7


def p52_7_1 : Plan := (.leaf (.leaf 514223686))

theorem h52_7_1 : Box.replay (testDisk 30) 52 7 45 p52_7_1 b52_7_1 = true := by decide +kernel


theorem ok52_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 52 7 (52-7) plan = true :=
  ⟨p52_7_1, h52_7_1⟩
def b53_2_1 : Box := Box.initial 53 2


def p53_2_1 : Plan := (.split (.leaf (.split (.leaf 540391232) (.leaf 681420602))) (.leaf (.leaf 252207172)))

theorem h53_2_1 : Box.replay (testDisk 30) 53 2 51 p53_2_1 b53_2_1 = true := by decide +kernel


theorem ok53_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 2 (53-2) plan = true :=
  ⟨p53_2_1, h53_2_1⟩
def b53_3_1 : Box := Box.initial 53 3


def p53_3_1 : Plan := (.split (.split (.leaf (.leaf 577705938)) (.leaf (.leaf 550785730))) (.leaf (.leaf 328507143)))

theorem h53_3_1 : Box.replay (testDisk 30) 53 3 50 p53_3_1 b53_3_1 = true := by decide +kernel


theorem ok53_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 3 (53-3) plan = true :=
  ⟨p53_3_1, h53_3_1⟩
def b53_4_1 : Box := Box.initial 53 4


def p53_4_1 : Plan := (.split (.leaf (.leaf 341603020)) (.leaf (.leaf 532833701)))

theorem h53_4_1 : Box.replay (testDisk 30) 53 4 49 p53_4_1 b53_4_1 = true := by decide +kernel


theorem ok53_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 4 (53-4) plan = true :=
  ⟨p53_4_1, h53_4_1⟩
def b53_5_1 : Box := Box.initial 53 5


def p53_5_1 : Plan := (.split (.leaf (.leaf 304386808)) (.leaf (.split (.leaf 498244447) (.leaf 574269604))))

theorem h53_5_1 : Box.replay (testDisk 30) 53 5 48 p53_5_1 b53_5_1 = true := by decide +kernel


theorem ok53_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 5 (53-5) plan = true :=
  ⟨p53_5_1, h53_5_1⟩
def b53_6_1 : Box := Box.initial 53 6


def p53_6_1 : Plan := (.split (.leaf (.leaf 499967527)) (.leaf (.split (.leaf 477497995) (.leaf 557374574))))

theorem h53_6_1 : Box.replay (testDisk 30) 53 6 47 p53_6_1 b53_6_1 = true := by decide +kernel


theorem ok53_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 6 (53-6) plan = true :=
  ⟨p53_6_1, h53_6_1⟩
def b53_7_1 : Box := Box.initial 53 7


def p53_7_1 : Plan := (.leaf (.leaf 517193496))

theorem h53_7_1 : Box.replay (testDisk 30) 53 7 46 p53_7_1 b53_7_1 = true := by decide +kernel


theorem ok53_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 53 7 (53-7) plan = true :=
  ⟨p53_7_1, h53_7_1⟩

end Borcea.DataRank.Replay
