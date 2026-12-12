import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b48_2_1 : Box := Box.initial 48 2


def p48_2_1 : Plan := (.split (.leaf (.split (.leaf 532872801) (.leaf 679449248))) (.leaf (.leaf 240340480)))

theorem h48_2_1 : Box.replay (testDisk 30) 48 2 46 p48_2_1 b48_2_1 = true := by decide +kernel


theorem ok48_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 2 (48-2) plan = true :=
  ⟨p48_2_1, h48_2_1⟩
def b48_3_1 : Box := Box.initial 48 3


def p48_3_1 : Plan := (.split (.split (.leaf (.leaf 569617734)) (.leaf (.leaf 542256080))) (.leaf (.leaf 298300466)))

theorem h48_3_1 : Box.replay (testDisk 30) 48 3 45 p48_3_1 b48_3_1 = true := by decide +kernel


theorem ok48_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 3 (48-3) plan = true :=
  ⟨p48_3_1, h48_3_1⟩
def b48_4_1 : Box := Box.initial 48 4


def p48_4_1 : Plan := (.split (.leaf (.leaf 285344778)) (.leaf (.leaf 522081841)))

theorem h48_4_1 : Box.replay (testDisk 30) 48 4 44 p48_4_1 b48_4_1 = true := by decide +kernel


theorem ok48_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 4 (48-4) plan = true :=
  ⟨p48_4_1, h48_4_1⟩
def b48_5_1 : Box := Box.initial 48 5


def p48_5_1 : Plan := (.split (.split (.leaf (.leaf 515094064)) (.leaf (.leaf 313342284))) (.split (.leaf (.leaf 508734528)) (.leaf (.leaf 562123508))))

theorem h48_5_1 : Box.replay (testDisk 30) 48 5 43 p48_5_1 b48_5_1 = true := by decide +kernel


theorem ok48_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 5 (48-5) plan = true :=
  ⟨p48_5_1, h48_5_1⟩
def b48_6_1 : Box := Box.initial 48 6


def p48_6_1 : Plan := (.split (.leaf (.leaf 437016087)) (.split (.leaf (.leaf 498759988)) (.leaf (.leaf 519760930))))

theorem h48_6_1 : Box.replay (testDisk 30) 48 6 42 p48_6_1 b48_6_1 = true := by decide +kernel


theorem ok48_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 6 (48-6) plan = true :=
  ⟨p48_6_1, h48_6_1⟩
def b48_7_1 : Box := Box.initial 48 7


def p48_7_1 : Plan := (.leaf (.leaf 501351876))

theorem h48_7_1 : Box.replay (testDisk 30) 48 7 41 p48_7_1 b48_7_1 = true := by decide +kernel


theorem ok48_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 48 7 (48-7) plan = true :=
  ⟨p48_7_1, h48_7_1⟩
def b49_2_1 : Box := Box.initial 49 2


def p49_2_1 : Plan := (.split (.leaf (.split (.leaf 534350656) (.leaf 679836804))) (.leaf (.leaf 243184870)))

theorem h49_2_1 : Box.replay (testDisk 30) 49 2 47 p49_2_1 b49_2_1 = true := by decide +kernel


theorem ok49_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 2 (49-2) plan = true :=
  ⟨p49_2_1, h49_2_1⟩
def b49_3_1 : Box := Box.initial 49 3


def p49_3_1 : Plan := (.split (.split (.leaf (.leaf 571363337)) (.leaf (.leaf 544139782))) (.leaf (.leaf 305145945)))

theorem h49_3_1 : Box.replay (testDisk 30) 49 3 46 p49_3_1 b49_3_1 = true := by decide +kernel


theorem ok49_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 3 (49-3) plan = true :=
  ⟨p49_3_1, h49_3_1⟩
def b49_4_1 : Box := Box.initial 49 4


def p49_4_1 : Plan := (.split (.leaf (.leaf 298594171)) (.leaf (.leaf 524293076)))

theorem h49_4_1 : Box.replay (testDisk 30) 49 4 45 p49_4_1 b49_4_1 = true := by decide +kernel


theorem ok49_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 4 (49-4) plan = true :=
  ⟨p49_4_1, h49_4_1⟩
def b49_5_1 : Box := Box.initial 49 5


def p49_5_1 : Plan := (.split (.split (.leaf (.leaf 517438356)) (.leaf (.leaf 341090726))) (.split (.leaf (.leaf 511181864)) (.leaf (.leaf 564336420))))

theorem h49_5_1 : Box.replay (testDisk 30) 49 5 44 p49_5_1 b49_5_1 = true := by decide +kernel


theorem ok49_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 5 (49-5) plan = true :=
  ⟨p49_5_1, h49_5_1⟩
def b49_6_1 : Box := Box.initial 49 6


def p49_6_1 : Plan := (.split (.leaf (.leaf 455385342)) (.split (.leaf (.leaf 501585710)) (.leaf (.leaf 522541784))))

theorem h49_6_1 : Box.replay (testDisk 30) 49 6 43 p49_6_1 b49_6_1 = true := by decide +kernel


theorem ok49_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 6 (49-6) plan = true :=
  ⟨p49_6_1, h49_6_1⟩
def b49_7_1 : Box := Box.initial 49 7


def p49_7_1 : Plan := (.leaf (.leaf 504827848))

theorem h49_7_1 : Box.replay (testDisk 30) 49 7 42 p49_7_1 b49_7_1 = true := by decide +kernel


theorem ok49_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 49 7 (49-7) plan = true :=
  ⟨p49_7_1, h49_7_1⟩
def b50_2_1 : Box := Box.initial 50 2


def p50_2_1 : Plan := (.split (.leaf (.split (.leaf 536017244) (.leaf 680207598))) (.leaf (.leaf 245580916)))

theorem h50_2_1 : Box.replay (testDisk 30) 50 2 48 p50_2_1 b50_2_1 = true := by decide +kernel


theorem ok50_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 2 (50-2) plan = true :=
  ⟨p50_2_1, h50_2_1⟩
def b50_3_1 : Box := Box.initial 50 3


def p50_3_1 : Plan := (.split (.split (.leaf (.leaf 573041852)) (.leaf (.leaf 545950107))) (.leaf (.leaf 311112621)))

theorem h50_3_1 : Box.replay (testDisk 30) 50 3 47 p50_3_1 b50_3_1 = true := by decide +kernel


theorem ok50_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 3 (50-3) plan = true :=
  ⟨p50_3_1, h50_3_1⟩
def b50_4_1 : Box := Box.initial 50 4


def p50_4_1 : Plan := (.split (.leaf (.leaf 310205620)) (.leaf (.leaf 526607600)))

theorem h50_4_1 : Box.replay (testDisk 30) 50 4 46 p50_4_1 b50_4_1 = true := by decide +kernel


theorem ok50_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 4 (50-4) plan = true :=
  ⟨p50_4_1, h50_4_1⟩
def b50_5_1 : Box := Box.initial 50 5


def p50_5_1 : Plan := (.split (.leaf (.split (.split (.leaf 252096206) (.leaf 394712958)) (.leaf 498802836))) (.leaf (.split (.split (.split (.leaf 461266817) (.leaf 513321267)) (.leaf 533659320)) (.split (.split (.leaf 570825846) (.leaf 587829243)) (.split (.leaf 604013886) (.leaf 619569872))))))

theorem h50_5_1 : Box.replay (testDisk 30) 50 5 45 p50_5_1 b50_5_1 = true := by decide +kernel


theorem ok50_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 5 (50-5) plan = true :=
  ⟨p50_5_1, h50_5_1⟩
def b50_6_1 : Box := Box.initial 50 6


def p50_6_1 : Plan := (.split (.leaf (.leaf 470830036)) (.leaf (.split (.split (.split (.split (.leaf 415264240) (.leaf 485409072)) (.leaf 504116528)) (.leaf 521096085)) (.split (.leaf 553374144) (.leaf 582792044)))))

theorem h50_6_1 : Box.replay (testDisk 30) 50 6 44 p50_6_1 b50_6_1 = true := by decide +kernel


theorem ok50_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 6 (50-6) plan = true :=
  ⟨p50_6_1, h50_6_1⟩
def b50_7_1 : Box := Box.initial 50 7


def p50_7_1 : Plan := (.leaf (.leaf 508148194))

theorem h50_7_1 : Box.replay (testDisk 30) 50 7 43 p50_7_1 b50_7_1 = true := by decide +kernel


theorem ok50_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 50 7 (50-7) plan = true :=
  ⟨p50_7_1, h50_7_1⟩

end Borcea.DataRank.Replay
