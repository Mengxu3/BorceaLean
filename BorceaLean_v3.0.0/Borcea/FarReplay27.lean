import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b27_2_1 : Box := Box.initial 27 2


def p27_2_1 : Plan := (.split (.split (.leaf (.leaf 575626779)) (.leaf (.leaf 485199821))) (.split (.leaf (.leaf 322356163)) (.leaf (.leaf 395066964))))

theorem h27_2_1 : Box.replay (testDisk 30) 27 2 25 p27_2_1 b27_2_1 = true := by decide +kernel


theorem ok27_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 2 (27-2) plan = true :=
  ⟨p27_2_1, h27_2_1⟩
def b27_3_1 : Box := Box.initial 27 3


def p27_3_1 : Plan := (.split (.split (.leaf (.leaf 456026627)) (.leaf (.split (.split (.split (.leaf 389802340) (.leaf 491313982)) (.leaf 535864217)) (.split (.leaf 595946900) (.leaf 643759174))))) (.split (.split (.leaf (.leaf 361068729)) (.leaf (.leaf 503884728))) (.leaf (.leaf 416865756))))

theorem h27_3_1 : Box.replay (testDisk 30) 27 3 24 p27_3_1 b27_3_1 = true := by decide +kernel


theorem ok27_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 3 (27-3) plan = true :=
  ⟨p27_3_1, h27_3_1⟩
def b27_4_1 : Box := Box.initial 27 4


def p27_4_1 : Plan := (.split (.split (.split (.leaf (.leaf 497808072)) (.leaf (.split (.split (.split (.leaf 282157808) (.leaf 372437058)) (.leaf 445023814)) (.leaf 518940166)))) (.split (.split (.leaf (.leaf 262781755)) (.leaf (.leaf 355150696))) (.leaf (.leaf 342518896)))) (.split (.split (.leaf (.split (.leaf 431231137) (.leaf 581723099))) (.leaf (.leaf 448941584))) (.leaf (.leaf 524760038))))

theorem h27_4_1 : Box.replay (testDisk 30) 27 4 23 p27_4_1 b27_4_1 = true := by decide +kernel


theorem ok27_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 4 (27-4) plan = true :=
  ⟨p27_4_1, h27_4_1⟩
def b27_5_1 : Box := Box.initial 27 5


def p27_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 425003740)) (.split (.leaf (.split (.leaf 397873294) (.leaf 530990256))) (.split (.leaf (.leaf 474499612)) (.leaf (.leaf 328562285))))) (.split (.leaf (.split (.leaf 107389475) (.leaf 261263528))) (.leaf (.leaf 341072840)))) (.split (.split (.split (.leaf (.split (.leaf 375154902) (.leaf 544323906))) (.leaf (.split (.leaf 337785902) (.leaf 556946428)))) (.split (.leaf (.leaf 330823681)) (.leaf (.leaf 436577302)))) (.split (.leaf (.leaf 388893074)) (.leaf (.leaf 498393056)))))

theorem h27_5_1 : Box.replay (testDisk 30) 27 5 22 p27_5_1 b27_5_1 = true := by decide +kernel


theorem ok27_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 5 (27-5) plan = true :=
  ⟨p27_5_1, h27_5_1⟩
def b27_6_1 : Box := Box.initial 27 6

def b27_6_2 : Box := (b27_6_1.contract 27 6).bisect.1


def p27_6_2 : Plan := (.split (.split (.split (.leaf (.leaf 348700520)) (.leaf (.leaf 191611345))) (.split (.split (.leaf (.leaf 370318280)) (.leaf (.leaf 485304782))) (.leaf (.leaf 408137888)))) (.split (.leaf (.split (.leaf 379561722) (.leaf 499080742))) (.split (.leaf (.leaf 158055016)) (.leaf (.leaf 297678832)))))

theorem h27_6_2 : Box.replay (testDisk 30) 27 6 21 p27_6_2 b27_6_2 = true := by decide +kernel

def b27_6_3 : Box := (b27_6_1.contract 27 6).bisect.2

def b27_6_6 : Box := (b27_6_3.contract 27 6).bisect.1


def p27_6_6 : Plan := (.split (.leaf (.split (.split (.leaf 327198424) (.leaf 496906066)) (.leaf 526377368))) (.split (.leaf (.leaf 373614789)) (.split (.leaf (.leaf 469937673)) (.leaf (.split (.leaf 227557429) (.leaf 527017961))))))

theorem h27_6_6 : Box.replay (testDisk 30) 27 6 21 p27_6_6 b27_6_6 = true := by decide +kernel

def b27_6_7 : Box := (b27_6_3.contract 27 6).bisect.2


def p27_6_7 : Plan := (.split (.split (.split (.split (.leaf (.leaf 402219031)) (.leaf (.split (.split (.split (.split (.leaf 183034550) (.leaf 276077807)) (.leaf 356724230)) (.leaf 483548888)) (.leaf 518431248)))) (.split (.leaf (.leaf 459010237)) (.leaf (.split (.leaf 197761660) (.leaf 511971008))))) (.split (.leaf (.leaf 461675590)) (.split (.leaf (.leaf 433488704)) (.leaf (.leaf 242560076))))) (.split (.leaf (.split (.split (.leaf 178699314) (.leaf 492561513)) (.leaf 530679036))) (.split (.leaf (.split (.leaf 192131941) (.leaf 523217296))) (.leaf (.leaf 199395346)))))

theorem h27_6_7 : Box.replay (testDisk 30) 27 6 21 p27_6_7 b27_6_7 = true := by decide +kernel


def p27_6_3 : Plan := .split p27_6_6 p27_6_7

theorem h27_6_3 : Box.replay (testDisk 30) 27 6 21 p27_6_3 b27_6_3 = true := by
  unfold p27_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h27_6_6, h27_6_7⟩


def p27_6_1 : Plan := .split p27_6_2 p27_6_3

theorem h27_6_1 : Box.replay (testDisk 30) 27 6 21 p27_6_1 b27_6_1 = true := by
  unfold p27_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h27_6_2, h27_6_3⟩


theorem ok27_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 6 (27-6) plan = true :=
  ⟨p27_6_1, h27_6_1⟩
def b27_7_1 : Box := Box.initial 27 7


def p27_7_1 : Plan := (.leaf (.leaf 160869140))

theorem h27_7_1 : Box.replay (testDisk 30) 27 7 20 p27_7_1 b27_7_1 = true := by decide +kernel


theorem ok27_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 27 7 (27-7) plan = true :=
  ⟨p27_7_1, h27_7_1⟩

end Borcea.DataRank.Replay
