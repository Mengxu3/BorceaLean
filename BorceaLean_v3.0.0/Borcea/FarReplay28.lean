import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b28_2_1 : Box := Box.initial 28 2


def p28_2_1 : Plan := (.split (.split (.leaf (.leaf 582712234)) (.leaf (.leaf 494179400))) (.split (.leaf (.leaf 382518705)) (.leaf (.leaf 324776802))))

theorem h28_2_1 : Box.replay (testDisk 30) 28 2 26 p28_2_1 b28_2_1 = true := by decide +kernel


theorem ok28_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 2 (28-2) plan = true :=
  ⟨p28_2_1, h28_2_1⟩
def b28_3_1 : Box := Box.initial 28 3


def p28_3_1 : Plan := (.split (.split (.leaf (.leaf 476002880)) (.leaf (.split (.split (.split (.leaf 410196130) (.leaf 506343529)) (.leaf 543213884)) (.split (.leaf 602838624) (.leaf 650541346))))) (.split (.split (.leaf (.leaf 381524139)) (.leaf (.leaf 501466771))) (.leaf (.leaf 423788072))))

theorem h28_3_1 : Box.replay (testDisk 30) 28 3 25 p28_3_1 b28_3_1 = true := by decide +kernel


theorem ok28_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 3 (28-3) plan = true :=
  ⟨p28_3_1, h28_3_1⟩
def b28_4_1 : Box := Box.initial 28 4


def p28_4_1 : Plan := (.split (.split (.split (.leaf (.leaf 510482882)) (.leaf (.split (.leaf 324361868) (.leaf 527478781)))) (.split (.leaf (.leaf 128341888)) (.leaf (.leaf 363724984)))) (.split (.split (.leaf (.split (.leaf 470836541) (.leaf 591980783))) (.leaf (.leaf 472856311))) (.leaf (.leaf 533369162))))

theorem h28_4_1 : Box.replay (testDisk 30) 28 4 24 p28_4_1 b28_4_1 = true := by decide +kernel


theorem ok28_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 4 (28-4) plan = true :=
  ⟨p28_4_1, h28_4_1⟩
def b28_5_1 : Box := Box.initial 28 5


def p28_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 469297536)) (.split (.leaf (.leaf 465349074)) (.split (.leaf (.leaf 491206680)) (.leaf (.leaf 334156049))))) (.split (.leaf (.split (.split (.split (.leaf 106282456) (.leaf 148497772)) (.leaf 188623616)) (.leaf 260029904))) (.leaf (.leaf 334430178)))) (.split (.split (.split (.leaf (.leaf 423476403)) (.leaf (.leaf 407843720))) (.leaf (.split (.split (.leaf 275394255) (.leaf 506639040)) (.leaf 547882504)))) (.leaf (.split (.split (.split (.leaf 349302595) (.leaf 505304826)) (.leaf 537228594)) (.leaf 593853568)))))

theorem h28_5_1 : Box.replay (testDisk 30) 28 5 23 p28_5_1 b28_5_1 = true := by decide +kernel


theorem ok28_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 5 (28-5) plan = true :=
  ⟨p28_5_1, h28_5_1⟩
def b28_6_1 : Box := Box.initial 28 6

def b28_6_2 : Box := (b28_6_1.contract 28 6).bisect.1


def p28_6_2 : Plan := (.split (.split (.leaf (.leaf 297771943)) (.split (.split (.split (.leaf (.leaf 471449166)) (.split (.leaf (.split (.split (.leaf 420259906) (.leaf 498606848)) (.leaf 518975168))) (.leaf (.leaf 493796765)))) (.leaf (.split (.leaf 400873186) (.leaf 509514832)))) (.leaf (.leaf 399037748)))) (.split (.split (.leaf (.leaf 257255176)) (.leaf (.leaf 176903448))) (.leaf (.leaf 327032784))))

theorem h28_6_2 : Box.replay (testDisk 30) 28 6 22 p28_6_2 b28_6_2 = true := by decide +kernel

def b28_6_3 : Box := (b28_6_1.contract 28 6).bisect.2

def b28_6_6 : Box := (b28_6_3.contract 28 6).bisect.1

def b28_6_12 : Box := (b28_6_6.contract 28 6).bisect.1


def p28_6_12 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 319926048) (.leaf 498716225)) (.leaf 530075144))) (.leaf (.split (.split (.leaf 264398622) (.leaf 500015887)) (.leaf 536684602)))) (.split (.leaf (.split (.split (.split (.leaf 282486422) (.leaf 437041573)) (.leaf 496793704)) (.leaf 529596636))) (.leaf (.split (.split (.leaf 211697236) (.leaf 489730711)) (.leaf 522111872))))) (.split (.leaf (.split (.leaf 290411590) (.leaf 542758672))) (.leaf (.split (.split (.leaf 251233003) (.leaf 500309304)) (.leaf 537933566)))))

theorem h28_6_12 : Box.replay (testDisk 30) 28 6 22 p28_6_12 b28_6_12 = true := by decide +kernel

def b28_6_13 : Box := (b28_6_6.contract 28 6).bisect.2


def p28_6_13 : Plan := (.split (.split (.leaf (.split (.split (.leaf 275490422) (.leaf 491573869)) (.leaf 520583744))) (.split (.leaf (.split (.split (.leaf 231142966) (.leaf 494448351)) (.leaf 529497404))) (.leaf (.split (.leaf 254869781) (.leaf 523480976))))) (.split (.leaf (.leaf 232834336)) (.leaf (.leaf 225148960))))

theorem h28_6_13 : Box.replay (testDisk 30) 28 6 22 p28_6_13 b28_6_13 = true := by decide +kernel


def p28_6_6 : Plan := .split p28_6_12 p28_6_13

theorem h28_6_6 : Box.replay (testDisk 30) 28 6 22 p28_6_6 b28_6_6 = true := by
  unfold p28_6_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h28_6_12, h28_6_13⟩

def b28_6_7 : Box := (b28_6_3.contract 28 6).bisect.2


def p28_6_7 : Plan := (.split (.leaf (.split (.split (.leaf 212703125) (.leaf 501760446)) (.leaf 544369060))) (.split (.leaf (.leaf 239820218)) (.leaf (.leaf 253704391))))

theorem h28_6_7 : Box.replay (testDisk 30) 28 6 22 p28_6_7 b28_6_7 = true := by decide +kernel


def p28_6_3 : Plan := .split p28_6_6 p28_6_7

theorem h28_6_3 : Box.replay (testDisk 30) 28 6 22 p28_6_3 b28_6_3 = true := by
  unfold p28_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h28_6_6, h28_6_7⟩


def p28_6_1 : Plan := .split p28_6_2 p28_6_3

theorem h28_6_1 : Box.replay (testDisk 30) 28 6 22 p28_6_1 b28_6_1 = true := by
  unfold p28_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h28_6_2, h28_6_3⟩


theorem ok28_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 6 (28-6) plan = true :=
  ⟨p28_6_1, h28_6_1⟩
def b28_7_1 : Box := Box.initial 28 7


def p28_7_1 : Plan := (.split (.leaf (.leaf 120916854)) (.leaf (.leaf 275075402)))

theorem h28_7_1 : Box.replay (testDisk 30) 28 7 21 p28_7_1 b28_7_1 = true := by decide +kernel


theorem ok28_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 28 7 (28-7) plan = true :=
  ⟨p28_7_1, h28_7_1⟩

end Borcea.DataRank.Replay
