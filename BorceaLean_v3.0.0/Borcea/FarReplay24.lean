import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b24_2_1 : Box := Box.initial 24 2


def p24_2_1 : Plan := (.split (.split (.leaf (.leaf 549906586)) (.leaf (.leaf 454886416))) (.split (.leaf (.leaf 306155553)) (.leaf (.leaf 370852780))))

theorem h24_2_1 : Box.replay (testDisk 30) 24 2 22 p24_2_1 b24_2_1 = true := by decide +kernel


theorem ok24_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 24 2 (24-2) plan = true :=
  ⟨p24_2_1, h24_2_1⟩
def b24_3_1 : Box := Box.initial 24 3


def p24_3_1 : Plan := (.split (.split (.leaf (.leaf 378666038)) (.split (.leaf (.split (.split (.leaf 440522775) (.leaf 553268286)) (.split (.leaf 611503198) (.leaf 658921472)))) (.leaf (.leaf 553843983)))) (.split (.split (.leaf (.leaf 285411930)) (.leaf (.leaf 502452878))) (.leaf (.leaf 386824916))))

theorem h24_3_1 : Box.replay (testDisk 30) 24 3 21 p24_3_1 b24_3_1 = true := by decide +kernel


theorem ok24_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 24 3 (24-3) plan = true :=
  ⟨p24_3_1, h24_3_1⟩
def b24_4_1 : Box := Box.initial 24 4


def p24_4_1 : Plan := (.split (.split (.split (.leaf (.leaf 395147642)) (.split (.leaf (.leaf 427416770)) (.split (.split (.leaf (.leaf 464990112)) (.leaf (.leaf 416599720))) (.leaf (.leaf 452164320))))) (.split (.leaf (.split (.leaf 107386700) (.leaf 247564167))) (.leaf (.leaf 341038002)))) (.split (.split (.split (.split (.leaf (.leaf 433547932)) (.leaf (.leaf 506133704))) (.leaf (.leaf 514241071))) (.leaf (.split (.leaf 313285664) (.leaf 567400257)))) (.leaf (.split (.split (.leaf 411462064) (.leaf 564311133)) (.leaf 630503649)))))

theorem h24_4_1 : Box.replay (testDisk 30) 24 4 20 p24_4_1 b24_4_1 = true := by decide +kernel


theorem ok24_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 24 4 (24-4) plan = true :=
  ⟨p24_4_1, h24_4_1⟩
def b24_5_1 : Box := Box.initial 24 5

def b24_5_2 : Box := (b24_5_1.contract 24 5).bisect.1


def p24_5_2 : Plan := (.split (.split (.leaf (.leaf 292205984)) (.split (.split (.leaf (.split (.leaf 402954592) (.leaf 510253132))) (.leaf (.leaf 366753805))) (.leaf (.leaf 433733860)))) (.split (.leaf (.leaf 104764292)) (.leaf (.leaf 354760038))))

theorem h24_5_2 : Box.replay (testDisk 30) 24 5 19 p24_5_2 b24_5_2 = true := by decide +kernel

def b24_5_3 : Box := (b24_5_1.contract 24 5).bisect.2


def p24_5_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 285956146) (.leaf 492957677)) (.leaf 526928246))) (.leaf (.leaf 336246509))) (.leaf (.split (.split (.leaf 259023857) (.leaf 499688240)) (.leaf 540436327)))) (.split (.leaf (.split (.split (.leaf 303914880) (.leaf 499546952)) (.leaf 534037888))) (.leaf (.split (.split (.leaf 178920920) (.leaf 445595664)) (.leaf 518206556))))) (.split (.leaf (.leaf 318858986)) (.leaf (.split (.split (.leaf 236382177) (.leaf 505707342)) (.leaf 551944980)))))

theorem h24_5_3 : Box.replay (testDisk 30) 24 5 19 p24_5_3 b24_5_3 = true := by decide +kernel


def p24_5_1 : Plan := .split p24_5_2 p24_5_3

theorem h24_5_1 : Box.replay (testDisk 30) 24 5 19 p24_5_1 b24_5_1 = true := by
  unfold p24_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h24_5_2, h24_5_3⟩


theorem ok24_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 24 5 (24-5) plan = true :=
  ⟨p24_5_1, h24_5_1⟩
def b24_6_1 : Box := Box.initial 24 6


def p24_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 114988231)) (.leaf (.leaf 274475310))) (.split (.leaf (.leaf 211468462)) (.split (.leaf (.leaf 93206126)) (.leaf (.leaf 205661834))))) (.split (.leaf (.leaf 332831412)) (.leaf (.split (.split (.leaf 227710458) (.leaf 385897840)) (.leaf 485795169)))))

theorem h24_6_1 : Box.replay (testDisk 30) 24 6 18 p24_6_1 b24_6_1 = true := by decide +kernel


theorem ok24_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 24 6 (24-6) plan = true :=
  ⟨p24_6_1, h24_6_1⟩

end Borcea.DataRank.Replay
