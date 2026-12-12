import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b25_2_1 : Box := Box.initial 25 2


def p25_2_1 : Plan := (.split (.split (.leaf (.leaf 559089024)) (.leaf (.leaf 465886437))) (.split (.leaf (.leaf 311995085)) (.leaf (.leaf 379801848))))

theorem h25_2_1 : Box.replay (testDisk 30) 25 2 23 p25_2_1 b25_2_1 = true := by decide +kernel


theorem ok25_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 25 2 (25-2) plan = true :=
  ⟨p25_2_1, h25_2_1⟩
def b25_3_1 : Box := Box.initial 25 3


def p25_3_1 : Plan := (.split (.split (.leaf (.leaf 408790790)) (.split (.leaf (.split (.leaf 475797020) (.leaf 622925848))) (.leaf (.leaf 559797948)))) (.split (.split (.leaf (.leaf 313373636)) (.leaf (.leaf 504882168))) (.leaf (.leaf 398467044))))

theorem h25_3_1 : Box.replay (testDisk 30) 25 3 22 p25_3_1 b25_3_1 = true := by decide +kernel


theorem ok25_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 25 3 (25-3) plan = true :=
  ⟨p25_3_1, h25_3_1⟩
def b25_4_1 : Box := Box.initial 25 4


def p25_4_1 : Plan := (.split (.split (.split (.leaf (.leaf 431303062)) (.split (.leaf (.leaf 481223044)) (.leaf (.split (.split (.split (.leaf 262965756) (.leaf 358389153)) (.leaf 434520482)) (.leaf 516389404))))) (.split (.split (.leaf (.leaf 272098130)) (.leaf (.leaf 309383576))) (.leaf (.leaf 343380148)))) (.split (.split (.leaf (.split (.split (.leaf 390005091) (.leaf 530214560)) (.leaf 574840584))) (.leaf (.leaf 372428100))) (.leaf (.split (.leaf 478914231) (.leaf 641829672)))))

theorem h25_4_1 : Box.replay (testDisk 30) 25 4 21 p25_4_1 b25_4_1 = true := by decide +kernel


theorem ok25_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 25 4 (25-4) plan = true :=
  ⟨p25_4_1, h25_4_1⟩
def b25_5_1 : Box := Box.initial 25 5

def b25_5_2 : Box := (b25_5_1.contract 25 5).bisect.1


def p25_5_2 : Plan := (.split (.split (.leaf (.leaf 332741765)) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 346269230) (.leaf 390382118)) (.leaf 429277658)) (.leaf 489920130)) (.leaf 513944860))) (.leaf (.leaf 333149324))) (.leaf (.leaf 400099122)))) (.split (.leaf (.leaf 98217443)) (.leaf (.leaf 378911923))))

theorem h25_5_2 : Box.replay (testDisk 30) 25 5 20 p25_5_2 b25_5_2 = true := by decide +kernel

def b25_5_3 : Box := (b25_5_1.contract 25 5).bisect.2


def p25_5_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 333149324) (.leaf 537323974))) (.leaf (.leaf 309349774))) (.leaf (.split (.leaf 305725582) (.leaf 551392632)))) (.split (.leaf (.split (.leaf 359924942) (.leaf 546561573))) (.leaf (.split (.leaf 224610086) (.leaf 527540756))))) (.split (.leaf (.leaf 362074944)) (.leaf (.split (.leaf 287202162) (.leaf 565520210)))))

theorem h25_5_3 : Box.replay (testDisk 30) 25 5 20 p25_5_3 b25_5_3 = true := by decide +kernel


def p25_5_1 : Plan := .split p25_5_2 p25_5_3

theorem h25_5_1 : Box.replay (testDisk 30) 25 5 20 p25_5_1 b25_5_1 = true := by
  unfold p25_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h25_5_2, h25_5_3⟩


theorem ok25_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 25 5 (25-5) plan = true :=
  ⟨p25_5_1, h25_5_1⟩
def b25_6_1 : Box := Box.initial 25 6


def p25_6_1 : Plan := (.split (.split (.split (.split (.leaf (.leaf 174689424)) (.leaf (.leaf 250225024))) (.leaf (.split (.leaf 271092104) (.leaf 481870135)))) (.split (.leaf (.leaf 274819003)) (.split (.leaf (.leaf 113913716)) (.leaf (.leaf 236601831))))) (.split (.leaf (.leaf 390768445)) (.split (.leaf (.leaf 319555285)) (.split (.leaf (.leaf 482194591)) (.split (.leaf (.leaf 382832623)) (.leaf (.leaf 496280126)))))))

theorem h25_6_1 : Box.replay (testDisk 30) 25 6 19 p25_6_1 b25_6_1 = true := by decide +kernel


theorem ok25_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 25 6 (25-6) plan = true :=
  ⟨p25_6_1, h25_6_1⟩

end Borcea.DataRank.Replay
