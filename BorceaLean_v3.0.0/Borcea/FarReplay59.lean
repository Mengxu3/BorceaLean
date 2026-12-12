import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b57_2_1 : Box := Box.initial 57 2


def p57_2_1 : Plan := (.split (.leaf (.split (.leaf 545345364) (.leaf 682950080))) (.leaf (.leaf 260224012)))

theorem h57_2_1 : Box.replay (testDisk 30) 57 2 55 p57_2_1 b57_2_1 = true := by decide +kernel


theorem ok57_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 2 (57-2) plan = true :=
  ⟨p57_2_1, h57_2_1⟩
def b57_3_1 : Box := Box.initial 57 3


def p57_3_1 : Plan := (.split (.split (.leaf (.leaf 583177507)) (.leaf (.leaf 556331960))) (.leaf (.leaf 348605578)))

theorem h57_3_1 : Box.replay (testDisk 30) 57 3 54 p57_3_1 b57_3_1 = true := by decide +kernel


theorem ok57_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 3 (57-3) plan = true :=
  ⟨p57_3_1, h57_3_1⟩
def b57_4_1 : Box := Box.initial 57 4


def p57_4_1 : Plan := (.split (.leaf (.leaf 376091472)) (.leaf (.leaf 539791992)))

theorem h57_4_1 : Box.replay (testDisk 30) 57 4 53 p57_4_1 b57_4_1 = true := by decide +kernel


theorem ok57_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 4 (57-4) plan = true :=
  ⟨p57_4_1, h57_4_1⟩
def b57_5_1 : Box := Box.initial 57 5


def p57_5_1 : Plan := (.split (.leaf (.leaf 362675744)) (.leaf (.leaf 507667584)))

theorem h57_5_1 : Box.replay (testDisk 30) 57 5 52 p57_5_1 b57_5_1 = true := by decide +kernel


theorem ok57_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 5 (57-5) plan = true :=
  ⟨p57_5_1, h57_5_1⟩
def b57_6_1 : Box := Box.initial 57 6


def p57_6_1 : Plan := (.split (.leaf (.leaf 507593060)) (.leaf (.leaf 504704644)))

theorem h57_6_1 : Box.replay (testDisk 30) 57 6 51 p57_6_1 b57_6_1 = true := by decide +kernel


theorem ok57_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 6 (57-6) plan = true :=
  ⟨p57_6_1, h57_6_1⟩
def b57_7_1 : Box := Box.initial 57 7


def p57_7_1 : Plan := (.leaf (.leaf 527758764))

theorem h57_7_1 : Box.replay (testDisk 30) 57 7 50 p57_7_1 b57_7_1 = true := by decide +kernel


theorem ok57_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 57 7 (57-7) plan = true :=
  ⟨p57_7_1, h57_7_1⟩
def b58_2_1 : Box := Box.initial 58 2


def p58_2_1 : Plan := (.split (.leaf (.split (.leaf 546369408) (.leaf 683216575))) (.leaf (.leaf 261977168)))

theorem h58_2_1 : Box.replay (testDisk 30) 58 2 56 p58_2_1 b58_2_1 = true := by decide +kernel


theorem ok58_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 2 (58-2) plan = true :=
  ⟨p58_2_1, h58_2_1⟩
def b58_3_1 : Box := Box.initial 58 3


def p58_3_1 : Plan := (.split (.split (.leaf (.leaf 584431438)) (.leaf (.leaf 557514513))) (.leaf (.leaf 352790792)))

theorem h58_3_1 : Box.replay (testDisk 30) 58 3 55 p58_3_1 b58_3_1 = true := by decide +kernel


theorem ok58_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 3 (58-3) plan = true :=
  ⟨p58_3_1, h58_3_1⟩
def b58_4_1 : Box := Box.initial 58 4


def p58_4_1 : Plan := (.split (.leaf (.leaf 383937676)) (.leaf (.leaf 541506628)))

theorem h58_4_1 : Box.replay (testDisk 30) 58 4 54 p58_4_1 b58_4_1 = true := by decide +kernel


theorem ok58_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 4 (58-4) plan = true :=
  ⟨p58_4_1, h58_4_1⟩
def b58_5_1 : Box := Box.initial 58 5


def p58_5_1 : Plan := (.split (.leaf (.leaf 376007618)) (.leaf (.leaf 509557376)))

theorem h58_5_1 : Box.replay (testDisk 30) 58 5 53 p58_5_1 b58_5_1 = true := by decide +kernel


theorem ok58_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 5 (58-5) plan = true :=
  ⟨p58_5_1, h58_5_1⟩
def b58_6_1 : Box := Box.initial 58 6


def p58_6_1 : Plan := (.split (.leaf (.leaf 509300389)) (.leaf (.leaf 506818600)))

theorem h58_6_1 : Box.replay (testDisk 30) 58 6 52 p58_6_1 b58_6_1 = true := by decide +kernel


theorem ok58_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 6 (58-6) plan = true :=
  ⟨p58_6_1, h58_6_1⟩
def b58_7_1 : Box := Box.initial 58 7


def p58_7_1 : Plan := (.leaf (.leaf 530044622))

theorem h58_7_1 : Box.replay (testDisk 30) 58 7 51 p58_7_1 b58_7_1 = true := by decide +kernel


theorem ok58_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 58 7 (58-7) plan = true :=
  ⟨p58_7_1, h58_7_1⟩
def b59_2_1 : Box := Box.initial 59 2


def p59_2_1 : Plan := (.split (.leaf (.split (.leaf 547565762) (.leaf 683473104))) (.leaf (.leaf 263675146)))

theorem h59_2_1 : Box.replay (testDisk 30) 59 2 57 p59_2_1 b59_2_1 = true := by decide +kernel


theorem ok59_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 2 (59-2) plan = true :=
  ⟨p59_2_1, h59_2_1⟩
def b59_3_1 : Box := Box.initial 59 3


def p59_3_1 : Plan := (.split (.leaf (.split (.split (.leaf 533746376) (.leaf 585472024)) (.split (.split (.leaf 627737792) (.leaf 646186659)) (.split (.leaf 663552772) (.split (.leaf 679957782) (.leaf 687776673)))))) (.leaf (.leaf 357263441)))

theorem h59_3_1 : Box.replay (testDisk 30) 59 3 56 p59_3_1 b59_3_1 = true := by decide +kernel


theorem ok59_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 3 (59-3) plan = true :=
  ⟨p59_3_1, h59_3_1⟩
def b59_4_1 : Box := Box.initial 59 4


def p59_4_1 : Plan := (.split (.leaf (.leaf 391443056)) (.leaf (.leaf 542995075)))

theorem h59_4_1 : Box.replay (testDisk 30) 59 4 55 p59_4_1 b59_4_1 = true := by decide +kernel


theorem ok59_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 4 (59-4) plan = true :=
  ⟨p59_4_1, h59_4_1⟩
def b59_5_1 : Box := Box.initial 59 5


def p59_5_1 : Plan := (.split (.leaf (.leaf 387545584)) (.leaf (.leaf 511562735)))

theorem h59_5_1 : Box.replay (testDisk 30) 59 5 54 p59_5_1 b59_5_1 = true := by decide +kernel


theorem ok59_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 5 (59-5) plan = true :=
  ⟨p59_5_1, h59_5_1⟩
def b59_6_1 : Box := Box.initial 59 6


def p59_6_1 : Plan := (.split (.leaf (.leaf 511157849)) (.leaf (.leaf 509040614)))

theorem h59_6_1 : Box.replay (testDisk 30) 59 6 53 p59_6_1 b59_6_1 = true := by decide +kernel


theorem ok59_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 6 (59-6) plan = true :=
  ⟨p59_6_1, h59_6_1⟩
def b59_7_1 : Box := Box.initial 59 7


def p59_7_1 : Plan := (.leaf (.leaf 532296913))

theorem h59_7_1 : Box.replay (testDisk 30) 59 7 52 p59_7_1 b59_7_1 = true := by decide +kernel


theorem ok59_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 59 7 (59-7) plan = true :=
  ⟨p59_7_1, h59_7_1⟩

end Borcea.DataRank.Replay
