import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b66_2_1 : Box := Box.initial 66 2


def p66_2_1 : Plan := (.split (.leaf (.leaf 554159244)) (.leaf (.leaf 274075608)))

theorem h66_2_1 : Box.replay (testDisk 30) 66 2 64 p66_2_1 b66_2_1 = true := by decide +kernel


theorem ok66_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 2 (66-2) plan = true :=
  ⟨p66_2_1, h66_2_1⟩
def b66_3_1 : Box := Box.initial 66 3


def p66_3_1 : Plan := (.split (.leaf (.split (.leaf 543873869) (.leaf 633136560))) (.leaf (.leaf 382727256)))

theorem h66_3_1 : Box.replay (testDisk 30) 66 3 63 p66_3_1 b66_3_1 = true := by decide +kernel


theorem ok66_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 3 (66-3) plan = true :=
  ⟨p66_3_1, h66_3_1⟩
def b66_4_1 : Box := Box.initial 66 4


def p66_4_1 : Plan := (.split (.leaf (.leaf 434694906)) (.leaf (.leaf 552279363)))

theorem h66_4_1 : Box.replay (testDisk 30) 66 4 62 p66_4_1 b66_4_1 = true := by decide +kernel


theorem ok66_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 4 (66-4) plan = true :=
  ⟨p66_4_1, h66_4_1⟩
def b66_5_1 : Box := Box.initial 66 5


def p66_5_1 : Plan := (.split (.leaf (.leaf 461826576)) (.leaf (.leaf 523024900)))

theorem h66_5_1 : Box.replay (testDisk 30) 66 5 61 p66_5_1 b66_5_1 = true := by decide +kernel


theorem ok66_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 5 (66-5) plan = true :=
  ⟨p66_5_1, h66_5_1⟩
def b66_6_1 : Box := Box.initial 66 6


def p66_6_1 : Plan := (.split (.leaf (.leaf 521455232)) (.leaf (.leaf 522163997)))

theorem h66_6_1 : Box.replay (testDisk 30) 66 6 60 p66_6_1 b66_6_1 = true := by decide +kernel


theorem ok66_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 6 (66-6) plan = true :=
  ⟨p66_6_1, h66_6_1⟩
def b66_7_1 : Box := Box.initial 66 7


def p66_7_1 : Plan := (.leaf (.leaf 546514816))

theorem h66_7_1 : Box.replay (testDisk 30) 66 7 59 p66_7_1 b66_7_1 = true := by decide +kernel


theorem ok66_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 66 7 (66-7) plan = true :=
  ⟨p66_7_1, h66_7_1⟩
def b67_2_1 : Box := Box.initial 67 2


def p67_2_1 : Plan := (.split (.leaf (.leaf 554907024)) (.leaf (.leaf 275380282)))

theorem h67_2_1 : Box.replay (testDisk 30) 67 2 65 p67_2_1 b67_2_1 = true := by decide +kernel


theorem ok67_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 2 (67-2) plan = true :=
  ⟨p67_2_1, h67_2_1⟩
def b67_3_1 : Box := Box.initial 67 3


def p67_3_1 : Plan := (.split (.leaf (.split (.leaf 545232658) (.leaf 633818160))) (.leaf (.leaf 385711176)))

theorem h67_3_1 : Box.replay (testDisk 30) 67 3 64 p67_3_1 b67_3_1 = true := by decide +kernel


theorem ok67_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 3 (67-3) plan = true :=
  ⟨p67_3_1, h67_3_1⟩
def b67_4_1 : Box := Box.initial 67 4


def p67_4_1 : Plan := (.split (.leaf (.leaf 440101888)) (.leaf (.leaf 553421240)))

theorem h67_4_1 : Box.replay (testDisk 30) 67 4 63 p67_4_1 b67_4_1 = true := by decide +kernel


theorem ok67_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 4 (67-4) plan = true :=
  ⟨p67_4_1, h67_4_1⟩
def b67_5_1 : Box := Box.initial 67 5


def p67_5_1 : Plan := (.split (.leaf (.leaf 474767975)) (.leaf (.leaf 524457126)))

theorem h67_5_1 : Box.replay (testDisk 30) 67 5 62 p67_5_1 b67_5_1 = true := by decide +kernel


theorem ok67_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 5 (67-5) plan = true :=
  ⟨p67_5_1, h67_5_1⟩
def b67_6_1 : Box := Box.initial 67 6


def p67_6_1 : Plan := (.split (.leaf (.leaf 522766487)) (.leaf (.leaf 523803308)))

theorem h67_6_1 : Box.replay (testDisk 30) 67 6 61 p67_6_1 b67_6_1 = true := by decide +kernel


theorem ok67_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 6 (67-6) plan = true :=
  ⟨p67_6_1, h67_6_1⟩
def b67_7_1 : Box := Box.initial 67 7


def p67_7_1 : Plan := (.leaf (.leaf 548271043))

theorem h67_7_1 : Box.replay (testDisk 30) 67 7 60 p67_7_1 b67_7_1 = true := by decide +kernel


theorem ok67_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 67 7 (67-7) plan = true :=
  ⟨p67_7_1, h67_7_1⟩
def b68_2_1 : Box := Box.initial 68 2


def p68_2_1 : Plan := (.split (.leaf (.leaf 555813308)) (.leaf (.leaf 276648444)))

theorem h68_2_1 : Box.replay (testDisk 30) 68 2 66 p68_2_1 b68_2_1 = true := by decide +kernel


theorem ok68_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 2 (68-2) plan = true :=
  ⟨p68_2_1, h68_2_1⟩
def b68_3_1 : Box := Box.initial 68 3


def p68_3_1 : Plan := (.split (.leaf (.split (.leaf 546406618) (.leaf 634479360))) (.leaf (.leaf 388971096)))

theorem h68_3_1 : Box.replay (testDisk 30) 68 3 65 p68_3_1 b68_3_1 = true := by decide +kernel


theorem ok68_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 3 (68-3) plan = true :=
  ⟨p68_3_1, h68_3_1⟩
def b68_4_1 : Box := Box.initial 68 4


def p68_4_1 : Plan := (.split (.leaf (.leaf 445310837)) (.leaf (.leaf 554531670)))

theorem h68_4_1 : Box.replay (testDisk 30) 68 4 64 p68_4_1 b68_4_1 = true := by decide +kernel


theorem ok68_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 4 (68-4) plan = true :=
  ⟨p68_4_1, h68_4_1⟩
def b68_5_1 : Box := Box.initial 68 5


def p68_5_1 : Plan := (.split (.leaf (.leaf 486224336)) (.leaf (.leaf 525850206)))

theorem h68_5_1 : Box.replay (testDisk 30) 68 5 63 p68_5_1 b68_5_1 = true := by decide +kernel


theorem ok68_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 5 (68-5) plan = true :=
  ⟨p68_5_1, h68_5_1⟩
def b68_6_1 : Box := Box.initial 68 6


def p68_6_1 : Plan := (.split (.leaf (.leaf 524222192)) (.leaf (.leaf 525247217)))

theorem h68_6_1 : Box.replay (testDisk 30) 68 6 62 p68_6_1 b68_6_1 = true := by decide +kernel


theorem ok68_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 6 (68-6) plan = true :=
  ⟨p68_6_1, h68_6_1⟩
def b68_7_1 : Box := Box.initial 68 7


def p68_7_1 : Plan := (.leaf (.leaf 549981040))

theorem h68_7_1 : Box.replay (testDisk 30) 68 7 61 p68_7_1 b68_7_1 = true := by decide +kernel


theorem ok68_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 68 7 (68-7) plan = true :=
  ⟨p68_7_1, h68_7_1⟩

end Borcea.DataRank.Replay
