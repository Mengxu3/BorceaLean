import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b42_2_1 : Box := Box.initial 42 2


def p42_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 520993480) (.leaf 614070344)) (.split (.leaf 676281920) (.leaf 719574084)))) (.leaf (.leaf 221938884)))

theorem h42_2_1 : Box.replay (testDisk 30) 42 2 40 p42_2_1 b42_2_1 = true := by decide +kernel


theorem ok42_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 2 (42-2) plan = true :=
  ⟨p42_2_1, h42_2_1⟩
def b42_3_1 : Box := Box.initial 42 3


def p42_3_1 : Plan := (.split (.split (.leaf (.leaf 557436852)) (.leaf (.leaf 529077635))) (.leaf (.leaf 249782371)))

theorem h42_3_1 : Box.replay (testDisk 30) 42 3 39 p42_3_1 b42_3_1 = true := by decide +kernel


theorem ok42_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 3 (42-3) plan = true :=
  ⟨p42_3_1, h42_3_1⟩
def b42_4_1 : Box := Box.initial 42 4


def p42_4_1 : Plan := (.split (.split (.leaf (.leaf 534732844)) (.split (.leaf (.leaf 408109292)) (.leaf (.leaf 533318368)))) (.leaf (.split (.leaf 496560240) (.leaf 597185578))))

theorem h42_4_1 : Box.replay (testDisk 30) 42 4 38 p42_4_1 b42_4_1 = true := by decide +kernel


theorem ok42_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 4 (42-4) plan = true :=
  ⟨p42_4_1, h42_4_1⟩
def b42_5_1 : Box := Box.initial 42 5


def p42_5_1 : Plan := (.split (.split (.leaf (.leaf 499111283)) (.split (.leaf (.leaf 366957861)) (.leaf (.leaf 513726708)))) (.split (.leaf (.leaf 471558654)) (.leaf (.leaf 546491606))))

theorem h42_5_1 : Box.replay (testDisk 30) 42 5 37 p42_5_1 b42_5_1 = true := by decide +kernel


theorem ok42_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 5 (42-5) plan = true :=
  ⟨p42_5_1, h42_5_1⟩
def b42_6_1 : Box := Box.initial 42 6


def p42_6_1 : Plan := (.split (.split (.leaf (.leaf 498424015)) (.leaf (.leaf 411134168))) (.split (.leaf (.split (.leaf 376783840) (.leaf 539799766))) (.leaf (.leaf 499570486))))

theorem h42_6_1 : Box.replay (testDisk 30) 42 6 36 p42_6_1 b42_6_1 = true := by decide +kernel


theorem ok42_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 6 (42-6) plan = true :=
  ⟨p42_6_1, h42_6_1⟩
def b42_7_1 : Box := Box.initial 42 7


def p42_7_1 : Plan := (.split (.leaf (.leaf 403115528)) (.leaf (.leaf 510121590)))

theorem h42_7_1 : Box.replay (testDisk 30) 42 7 35 p42_7_1 b42_7_1 = true := by decide +kernel


theorem ok42_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 42 7 (42-7) plan = true :=
  ⟨p42_7_1, h42_7_1⟩
def b43_2_1 : Box := Box.initial 43 2


def p43_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 523259405) (.leaf 615111293)) (.split (.leaf 676796905) (.leaf 719928512)))) (.leaf (.leaf 225635965)))

theorem h43_2_1 : Box.replay (testDisk 30) 43 2 41 p43_2_1 b43_2_1 = true := by decide +kernel


theorem ok43_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 2 (43-2) plan = true :=
  ⟨p43_2_1, h43_2_1⟩
def b43_3_1 : Box := Box.initial 43 3


def p43_3_1 : Plan := (.split (.split (.leaf (.leaf 559697907)) (.leaf (.leaf 531760128))) (.leaf (.leaf 259092668)))

theorem h43_3_1 : Box.replay (testDisk 30) 43 3 40 p43_3_1 b43_3_1 = true := by decide +kernel


theorem ok43_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 3 (43-3) plan = true :=
  ⟨p43_3_1, h43_3_1⟩
def b43_4_1 : Box := Box.initial 43 4


def p43_4_1 : Plan := (.split (.split (.leaf (.leaf 537169264)) (.split (.leaf (.leaf 418310916)) (.leaf (.leaf 535473152)))) (.leaf (.split (.leaf 506497588) (.leaf 598513319))))

theorem h43_4_1 : Box.replay (testDisk 30) 43 4 39 p43_4_1 b43_4_1 = true := by decide +kernel


theorem ok43_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 4 (43-4) plan = true :=
  ⟨p43_4_1, h43_4_1⟩
def b43_5_1 : Box := Box.initial 43 5


def p43_5_1 : Plan := (.split (.split (.leaf (.leaf 502120352)) (.split (.leaf (.leaf 384519492)) (.leaf (.leaf 518067169)))) (.split (.leaf (.leaf 486842175)) (.leaf (.leaf 549354554))))

theorem h43_5_1 : Box.replay (testDisk 30) 43 5 38 p43_5_1 b43_5_1 = true := by decide +kernel


theorem ok43_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 5 (43-5) plan = true :=
  ⟨p43_5_1, h43_5_1⟩
def b43_6_1 : Box := Box.initial 43 6


def p43_6_1 : Plan := (.split (.split (.leaf (.leaf 504009529)) (.leaf (.leaf 432823613))) (.split (.leaf (.split (.leaf 404353430) (.leaf 541854600))) (.leaf (.leaf 503596336))))

theorem h43_6_1 : Box.replay (testDisk 30) 43 6 37 p43_6_1 b43_6_1 = true := by decide +kernel


theorem ok43_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 6 (43-6) plan = true :=
  ⟨p43_6_1, h43_6_1⟩
def b43_7_1 : Box := Box.initial 43 7


def p43_7_1 : Plan := (.split (.leaf (.leaf 434574584)) (.leaf (.leaf 513125364)))

theorem h43_7_1 : Box.replay (testDisk 30) 43 7 36 p43_7_1 b43_7_1 = true := by decide +kernel


theorem ok43_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 43 7 (43-7) plan = true :=
  ⟨p43_7_1, h43_7_1⟩
def b44_2_1 : Box := Box.initial 44 2


def p44_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 525422336) (.leaf 616354605)) (.split (.leaf 677286476) (.leaf 720268311)))) (.leaf (.leaf 228773951)))

theorem h44_2_1 : Box.replay (testDisk 30) 44 2 42 p44_2_1 b44_2_1 = true := by decide +kernel


theorem ok44_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 2 (44-2) plan = true :=
  ⟨p44_2_1, h44_2_1⟩
def b44_3_1 : Box := Box.initial 44 3


def p44_3_1 : Plan := (.split (.split (.leaf (.leaf 561858134)) (.leaf (.leaf 534094720))) (.leaf (.leaf 267906064)))

theorem h44_3_1 : Box.replay (testDisk 30) 44 3 41 p44_3_1 b44_3_1 = true := by decide +kernel


theorem ok44_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 3 (44-3) plan = true :=
  ⟨p44_3_1, h44_3_1⟩
def b44_4_1 : Box := Box.initial 44 4


def p44_4_1 : Plan := (.split (.leaf (.split (.split (.leaf 227441568) (.leaf 356473728)) (.leaf 454768222))) (.leaf (.split (.leaf 511282057) (.leaf 600036456))))

theorem h44_4_1 : Box.replay (testDisk 30) 44 4 40 p44_4_1 b44_4_1 = true := by decide +kernel


theorem ok44_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 4 (44-4) plan = true :=
  ⟨p44_4_1, h44_4_1⟩
def b44_5_1 : Box := Box.initial 44 5


def p44_5_1 : Plan := (.split (.split (.leaf (.leaf 504984807)) (.split (.leaf (.leaf 400898823)) (.leaf (.leaf 522198531)))) (.split (.leaf (.leaf 497862580)) (.leaf (.leaf 552050320))))

theorem h44_5_1 : Box.replay (testDisk 30) 44 5 39 p44_5_1 b44_5_1 = true := by decide +kernel


theorem ok44_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 5 (44-5) plan = true :=
  ⟨p44_5_1, h44_5_1⟩
def b44_6_1 : Box := Box.initial 44 6


def p44_6_1 : Plan := (.split (.leaf (.split (.split (.split (.leaf 318436848) (.leaf 374081104)) (.leaf 423804728)) (.leaf 497249280))) (.split (.leaf (.leaf 430052896)) (.leaf (.leaf 507000256))))

theorem h44_6_1 : Box.replay (testDisk 30) 44 6 38 p44_6_1 b44_6_1 = true := by decide +kernel


theorem ok44_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 6 (44-6) plan = true :=
  ⟨p44_6_1, h44_6_1⟩
def b44_7_1 : Box := Box.initial 44 7


def p44_7_1 : Plan := (.split (.leaf (.leaf 467798192)) (.leaf (.leaf 516002901)))

theorem h44_7_1 : Box.replay (testDisk 30) 44 7 37 p44_7_1 b44_7_1 = true := by decide +kernel


theorem ok44_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 44 7 (44-7) plan = true :=
  ⟨p44_7_1, h44_7_1⟩

end Borcea.DataRank.Replay
