import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b10_2_1 : Box := Box.initial 10 2

def b10_2_2 : Box := (b10_2_1.contract 10 2).bisect.1


def p10_2_2 : Plan := (.split (.split (.leaf (.leaf 364591480)) (.leaf (.split (.leaf 292117632) (.leaf 455987103)))) (.split (.leaf (.leaf 125582762)) (.split (.leaf (.split (.leaf 287755099) (.leaf 447799110))) (.leaf (.leaf 334473506)))))

theorem h10_2_2 : Box.replay (testDisk 30) 10 2 8 p10_2_2 b10_2_2 = true := by decide +kernel

def b10_2_3 : Box := (b10_2_1.contract 10 2).bisect.2

def b10_2_6 : Box := (b10_2_3.contract 10 2).bisect.1

def b10_2_12 : Box := (b10_2_6.contract 10 2).bisect.1


def p10_2_12 : Plan := (.split (.split (.split (.leaf (.split (.leaf 408841856) (.leaf 568250792))) (.leaf (.split (.split (.leaf 413047376) (.leaf 557083425)) (.leaf 638953380)))) (.split (.leaf (.leaf 468852672)) (.leaf (.leaf 559674074)))) (.leaf (.split (.split (.leaf 383471812) (.leaf 536639469)) (.leaf 620622326))))

theorem h10_2_12 : Box.replay (testDisk 30) 10 2 8 p10_2_12 b10_2_12 = true := by decide +kernel

def b10_2_13 : Box := (b10_2_6.contract 10 2).bisect.2


def p10_2_13 : Plan := (.split (.leaf (.split (.split (.split (.leaf 431402954) (.leaf 546905042)) (.leaf 618203678)) (.split (.leaf 705767800) (.split (.leaf 770959774) (.leaf 798839980))))) (.leaf (.split (.split (.split (.leaf 403336997) (.leaf 532529670)) (.leaf 608667882)) (.split (.leaf 701223092) (.leaf 769164071)))))

theorem h10_2_13 : Box.replay (testDisk 30) 10 2 8 p10_2_13 b10_2_13 = true := by decide +kernel


def p10_2_6 : Plan := .split p10_2_12 p10_2_13

theorem h10_2_6 : Box.replay (testDisk 30) 10 2 8 p10_2_6 b10_2_6 = true := by
  unfold p10_2_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_2_12, h10_2_13⟩

def b10_2_7 : Box := (b10_2_3.contract 10 2).bisect.2


def p10_2_7 : Plan := (.leaf (.split (.split (.leaf 419958224) (.leaf 536681688)) (.leaf 609814909)))

theorem h10_2_7 : Box.replay (testDisk 30) 10 2 8 p10_2_7 b10_2_7 = true := by decide +kernel


def p10_2_3 : Plan := .split p10_2_6 p10_2_7

theorem h10_2_3 : Box.replay (testDisk 30) 10 2 8 p10_2_3 b10_2_3 = true := by
  unfold p10_2_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_2_6, h10_2_7⟩


def p10_2_1 : Plan := .split p10_2_2 p10_2_3

theorem h10_2_1 : Box.replay (testDisk 30) 10 2 8 p10_2_1 b10_2_1 = true := by
  unfold p10_2_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_2_2, h10_2_3⟩


theorem ok10_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 10 2 (10-2) plan = true :=
  ⟨p10_2_1, h10_2_1⟩
def b10_3_1 : Box := Box.initial 10 3

def b10_3_2 : Box := (b10_3_1.contract 10 3).bisect.1

def b10_3_4 : Box := (b10_3_2.contract 10 3).bisect.1

def b10_3_8 : Box := (b10_3_4.contract 10 3).bisect.1


def p10_3_8 : Plan := (.split (.split (.split (.leaf (.leaf 223933034)) (.split (.split (.split (.leaf (.leaf 253810192)) (.leaf (.split (.leaf 285986992) (.leaf 438586080)))) (.split (.leaf (.leaf 260487168)) (.leaf (.leaf 299258604)))) (.leaf (.leaf 317496484)))) (.split (.leaf (.leaf 103733030)) (.split (.leaf (.leaf 249906782)) (.leaf (.leaf 264918427))))) (.leaf (.split (.split (.split (.leaf 225143992) (.leaf 272918453)) (.leaf 315812988)) (.leaf 387293172))))

theorem h10_3_8 : Box.replay (testDisk 30) 10 3 7 p10_3_8 b10_3_8 = true := by decide +kernel

def b10_3_9 : Box := (b10_3_4.contract 10 3).bisect.2

def b10_3_18 : Box := (b10_3_9.contract 10 3).bisect.1


def p10_3_18 : Plan := (.split (.split (.split (.leaf (.split (.leaf 329240968) (.leaf 492216076))) (.leaf (.leaf 458524120))) (.leaf (.leaf 447345611))) (.split (.split (.leaf (.split (.leaf 336571987) (.leaf 500803712))) (.leaf (.split (.leaf 405164544) (.leaf 539313187)))) (.leaf (.leaf 384691172))))

theorem h10_3_18 : Box.replay (testDisk 30) 10 3 7 p10_3_18 b10_3_18 = true := by decide +kernel

def b10_3_19 : Box := (b10_3_9.contract 10 3).bisect.2


def p10_3_19 : Plan := (.split (.split (.split (.split (.split (.leaf (.leaf 355670360)) (.leaf (.leaf 352808380))) (.leaf (.split (.split (.leaf 307744234) (.leaf 418359459)) (.leaf 495988224)))) (.split (.leaf (.split (.leaf 343070830) (.leaf 512352816))) (.leaf (.split (.leaf 297710455) (.leaf 484216550))))) (.split (.leaf (.leaf 486198250)) (.split (.split (.leaf (.leaf 360813554)) (.leaf (.leaf 548259042))) (.leaf (.leaf 542828848))))) (.leaf (.split (.split (.leaf 275940788) (.leaf 392612706)) (.leaf 474870794))))

theorem h10_3_19 : Box.replay (testDisk 30) 10 3 7 p10_3_19 b10_3_19 = true := by decide +kernel


def p10_3_9 : Plan := .split p10_3_18 p10_3_19

theorem h10_3_9 : Box.replay (testDisk 30) 10 3 7 p10_3_9 b10_3_9 = true := by
  unfold p10_3_9
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_18, h10_3_19⟩


def p10_3_4 : Plan := .split p10_3_8 p10_3_9

theorem h10_3_4 : Box.replay (testDisk 30) 10 3 7 p10_3_4 b10_3_4 = true := by
  unfold p10_3_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_8, h10_3_9⟩

def b10_3_5 : Box := (b10_3_2.contract 10 3).bisect.2


def p10_3_5 : Plan := (.split (.leaf (.leaf 138486144)) (.split (.split (.leaf (.leaf 179839896)) (.leaf (.leaf 226250220))) (.leaf (.leaf 167923948))))

theorem h10_3_5 : Box.replay (testDisk 30) 10 3 7 p10_3_5 b10_3_5 = true := by decide +kernel


def p10_3_2 : Plan := .split p10_3_4 p10_3_5

theorem h10_3_2 : Box.replay (testDisk 30) 10 3 7 p10_3_2 b10_3_2 = true := by
  unfold p10_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_4, h10_3_5⟩

def b10_3_3 : Box := (b10_3_1.contract 10 3).bisect.2

def b10_3_6 : Box := (b10_3_3.contract 10 3).bisect.1

def b10_3_12 : Box := (b10_3_6.contract 10 3).bisect.1


def p10_3_12 : Plan := (.split (.split (.split (.leaf (.leaf 343928214)) (.leaf (.split (.split (.leaf 272434032) (.leaf 377217620)) (.leaf 453628621)))) (.split (.leaf (.leaf 210348784)) (.leaf (.split (.split (.split (.split (.leaf 196884992) (.leaf 227898094)) (.leaf 258338891)) (.leaf 312824902)) (.leaf 398528120))))) (.split (.leaf (.split (.leaf 290232554) (.leaf 454264338))) (.split (.leaf (.leaf 229891982)) (.leaf (.split (.split (.split (.leaf 164524016) (.leaf 223814076)) (.leaf 277282532)) (.leaf 363745016))))))

theorem h10_3_12 : Box.replay (testDisk 30) 10 3 7 p10_3_12 b10_3_12 = true := by decide +kernel

def b10_3_13 : Box := (b10_3_6.contract 10 3).bisect.2

def b10_3_26 : Box := (b10_3_13.contract 10 3).bisect.1


def p10_3_26 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 312401334) (.leaf 350172234)) (.leaf 383536882)) (.leaf 439378324)) (.leaf 522147951))) (.leaf (.split (.leaf 315805396) (.leaf 520694572)))) (.leaf (.split (.split (.split (.leaf 291331459) (.leaf 361936912)) (.leaf 420023874)) (.leaf 504890440)))) (.leaf (.split (.split (.leaf 436762861) (.leaf 531497979)) (.leaf 577247720)))) (.leaf (.leaf 417897287)))

theorem h10_3_26 : Box.replay (testDisk 30) 10 3 7 p10_3_26 b10_3_26 = true := by decide +kernel

def b10_3_27 : Box := (b10_3_13.contract 10 3).bisect.2

def b10_3_54 : Box := (b10_3_27.contract 10 3).bisect.1


def p10_3_54 : Plan := (.split (.split (.split (.split (.leaf (.leaf 324193480)) (.leaf (.leaf 322680864))) (.leaf (.split (.split (.split (.split (.leaf 260453700) (.leaf 300447776)) (.leaf 338352676)) (.leaf 401887416)) (.leaf 496246860)))) (.split (.leaf (.split (.split (.split (.leaf 292491324) (.leaf 366401048)) (.leaf 424845148)) (.leaf 512472042))) (.leaf (.split (.split (.split (.leaf 239759168) (.leaf 318498188)) (.leaf 383870208)) (.leaf 479624657))))) (.split (.leaf (.leaf 490499223)) (.split (.split (.leaf (.leaf 381778360)) (.leaf (.leaf 573269034))) (.leaf (.leaf 590402144)))))

theorem h10_3_54 : Box.replay (testDisk 30) 10 3 7 p10_3_54 b10_3_54 = true := by decide +kernel

def b10_3_55 : Box := (b10_3_27.contract 10 3).bisect.2


def p10_3_55 : Plan := (.leaf (.split (.split (.split (.leaf 230647424) (.leaf 312219916)) (.leaf 379306585)) (.leaf 477312220)))

theorem h10_3_55 : Box.replay (testDisk 30) 10 3 7 p10_3_55 b10_3_55 = true := by decide +kernel


def p10_3_27 : Plan := .split p10_3_54 p10_3_55

theorem h10_3_27 : Box.replay (testDisk 30) 10 3 7 p10_3_27 b10_3_27 = true := by
  unfold p10_3_27
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_54, h10_3_55⟩


def p10_3_13 : Plan := .split p10_3_26 p10_3_27

theorem h10_3_13 : Box.replay (testDisk 30) 10 3 7 p10_3_13 b10_3_13 = true := by
  unfold p10_3_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_26, h10_3_27⟩


def p10_3_6 : Plan := .split p10_3_12 p10_3_13

theorem h10_3_6 : Box.replay (testDisk 30) 10 3 7 p10_3_6 b10_3_6 = true := by
  unfold p10_3_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_12, h10_3_13⟩

def b10_3_7 : Box := (b10_3_3.contract 10 3).bisect.2


def p10_3_7 : Plan := (.split (.split (.split (.leaf (.leaf 148084831)) (.leaf (.leaf 365080316))) (.leaf (.leaf 329375114))) (.split (.split (.leaf (.leaf 92614944)) (.leaf (.leaf 178623540))) (.leaf (.leaf 112228508))))

theorem h10_3_7 : Box.replay (testDisk 30) 10 3 7 p10_3_7 b10_3_7 = true := by decide +kernel


def p10_3_3 : Plan := .split p10_3_6 p10_3_7

theorem h10_3_3 : Box.replay (testDisk 30) 10 3 7 p10_3_3 b10_3_3 = true := by
  unfold p10_3_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_6, h10_3_7⟩


def p10_3_1 : Plan := .split p10_3_2 p10_3_3

theorem h10_3_1 : Box.replay (testDisk 30) 10 3 7 p10_3_1 b10_3_1 = true := by
  unfold p10_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h10_3_2, h10_3_3⟩


theorem ok10_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 10 3 (10-3) plan = true :=
  ⟨p10_3_1, h10_3_1⟩

end Borcea.Far.Replay
