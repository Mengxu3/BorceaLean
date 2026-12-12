import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b19_2_1 : Box := Box.initial 19 2


def p19_2_1 : Plan := (.split (.split (.leaf (.leaf 499313248)) (.split (.leaf (.split (.leaf 536485144) (.leaf 708664939))) (.leaf (.leaf 435024656)))) (.split (.leaf (.leaf 267504885)) (.leaf (.leaf 340219302))))

theorem h19_2_1 : Box.replay (testDisk 30) 19 2 17 p19_2_1 b19_2_1 = true := by decide +kernel


theorem ok19_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 19 2 (19-2) plan = true :=
  ⟨p19_2_1, h19_2_1⟩
def b19_3_1 : Box := Box.initial 19 3


def p19_3_1 : Plan := (.split (.split (.split (.leaf (.split (.leaf 502115344) (.leaf 583299626))) (.split (.leaf (.leaf 443719174)) (.leaf (.split (.leaf 285284164) (.leaf 500083312))))) (.split (.split (.leaf (.split (.split (.split (.leaf 379378810) (.leaf 477061368)) (.leaf 525850338)) (.leaf 583299626))) (.leaf (.split (.leaf 527871304) (.leaf 691939164)))) (.leaf (.split (.leaf 419226244) (.leaf 608629530))))) (.split (.split (.leaf (.leaf 214495593)) (.leaf (.leaf 450455994))) (.leaf (.leaf 321326916))))

theorem h19_3_1 : Box.replay (testDisk 30) 19 3 16 p19_3_1 b19_3_1 = true := by decide +kernel


theorem ok19_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 19 3 (19-3) plan = true :=
  ⟨p19_3_1, h19_3_1⟩
def b19_4_1 : Box := Box.initial 19 4

def b19_4_2 : Box := (b19_4_1.contract 19 4).bisect.1


def p19_4_2 : Plan := (.split (.split (.leaf (.leaf 305209336)) (.split (.split (.split (.leaf (.leaf 485378405)) (.split (.split (.leaf (.split (.split (.split (.leaf 376562090) (.leaf 469758592)) (.leaf 509882068)) (.leaf 546490561))) (.leaf (.split (.leaf 382612311) (.leaf 540650432)))) (.leaf (.leaf 481151322)))) (.split (.leaf (.leaf 362232356)) (.leaf (.leaf 368614844)))) (.leaf (.split (.leaf 317479156) (.leaf 519582298))))) (.split (.split (.split (.leaf (.leaf 233057090)) (.leaf (.leaf 281994220))) (.leaf (.leaf 222430326))) (.leaf (.leaf 346938500))))

theorem h19_4_2 : Box.replay (testDisk 30) 19 4 15 p19_4_2 b19_4_2 = true := by decide +kernel

def b19_4_3 : Box := (b19_4_1.contract 19 4).bisect.2

def b19_4_6 : Box := (b19_4_3.contract 19 4).bisect.1

def b19_4_12 : Box := (b19_4_6.contract 19 4).bisect.1

def b19_4_24 : Box := (b19_4_12.contract 19 4).bisect.1

def b19_4_48 : Box := (b19_4_24.contract 19 4).bisect.1


def p19_4_48 : Plan := (.split (.split (.split (.leaf (.split (.leaf 421367623) (.leaf 568613494))) (.leaf (.split (.leaf 404073302) (.leaf 577837116)))) (.leaf (.split (.split (.split (.split (.leaf 314289600) (.leaf 389667168)) (.leaf 451301488)) (.leaf 513386520)) (.leaf 560536896)))) (.leaf (.split (.leaf 428298660) (.leaf 576654912))))

theorem h19_4_48 : Box.replay (testDisk 30) 19 4 15 p19_4_48 b19_4_48 = true := by decide +kernel

def b19_4_49 : Box := (b19_4_24.contract 19 4).bisect.2


def p19_4_49 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 378457020) (.leaf 533040630)) (.leaf 586330275))) (.leaf (.split (.leaf 399013510) (.leaf 604556816)))) (.leaf (.split (.leaf 368589361) (.leaf 591320271)))) (.leaf (.split (.split (.leaf 376196598) (.leaf 533391040)) (.leaf 587083040))))

theorem h19_4_49 : Box.replay (testDisk 30) 19 4 15 p19_4_49 b19_4_49 = true := by decide +kernel


def p19_4_24 : Plan := .split p19_4_48 p19_4_49

theorem h19_4_24 : Box.replay (testDisk 30) 19 4 15 p19_4_24 b19_4_24 = true := by
  unfold p19_4_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_4_48, h19_4_49⟩

def b19_4_25 : Box := (b19_4_12.contract 19 4).bisect.2


def p19_4_25 : Plan := (.split (.leaf (.split (.leaf 312516504) (.leaf 560969736))) (.leaf (.split (.split (.leaf 291248620) (.leaf 509444889)) (.leaf 558237640))))

theorem h19_4_25 : Box.replay (testDisk 30) 19 4 15 p19_4_25 b19_4_25 = true := by decide +kernel


def p19_4_12 : Plan := .split p19_4_24 p19_4_25

theorem h19_4_12 : Box.replay (testDisk 30) 19 4 15 p19_4_12 b19_4_12 = true := by
  unfold p19_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_4_24, h19_4_25⟩

def b19_4_13 : Box := (b19_4_6.contract 19 4).bisect.2


def p19_4_13 : Plan := (.split (.split (.leaf (.leaf 419136974)) (.leaf (.split (.split (.leaf 345285880) (.leaf 520173260)) (.leaf 569493352)))) (.split (.leaf (.leaf 303648549)) (.leaf (.leaf 502601447))))

theorem h19_4_13 : Box.replay (testDisk 30) 19 4 15 p19_4_13 b19_4_13 = true := by decide +kernel


def p19_4_6 : Plan := .split p19_4_12 p19_4_13

theorem h19_4_6 : Box.replay (testDisk 30) 19 4 15 p19_4_6 b19_4_6 = true := by
  unfold p19_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_4_12, h19_4_13⟩

def b19_4_7 : Box := (b19_4_3.contract 19 4).bisect.2


def p19_4_7 : Plan := (.split (.split (.leaf (.leaf 567227990)) (.leaf (.split (.leaf 399982488) (.leaf 615032698)))) (.split (.leaf (.split (.leaf 369006196) (.leaf 595074716))) (.leaf (.leaf 512041696))))

theorem h19_4_7 : Box.replay (testDisk 30) 19 4 15 p19_4_7 b19_4_7 = true := by decide +kernel


def p19_4_3 : Plan := .split p19_4_6 p19_4_7

theorem h19_4_3 : Box.replay (testDisk 30) 19 4 15 p19_4_3 b19_4_3 = true := by
  unfold p19_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_4_6, h19_4_7⟩


def p19_4_1 : Plan := .split p19_4_2 p19_4_3

theorem h19_4_1 : Box.replay (testDisk 30) 19 4 15 p19_4_1 b19_4_1 = true := by
  unfold p19_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_4_2, h19_4_3⟩


theorem ok19_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 19 4 (19-4) plan = true :=
  ⟨p19_4_1, h19_4_1⟩
def b19_5_1 : Box := Box.initial 19 5

def b19_5_2 : Box := (b19_5_1.contract 19 5).bisect.1

def b19_5_4 : Box := (b19_5_2.contract 19 5).bisect.1


def p19_5_4 : Plan := (.split (.split (.leaf (.leaf 252361224)) (.split (.leaf (.leaf 198898080)) (.leaf (.leaf 199546488)))) (.split (.split (.split (.split (.split (.leaf (.leaf 367543085)) (.leaf (.leaf 379370995))) (.leaf (.leaf 438432568))) (.leaf (.leaf 350467484))) (.split (.split (.leaf (.leaf 429023072)) (.leaf (.leaf 468102118))) (.leaf (.split (.split (.leaf 419930296) (.leaf 490548479)) (.leaf 510331974))))) (.split (.split (.leaf (.leaf 416346999)) (.leaf (.split (.leaf 386666566) (.leaf 503146110)))) (.leaf (.split (.leaf 305375522) (.leaf 487821201))))))

theorem h19_5_4 : Box.replay (testDisk 30) 19 5 14 p19_5_4 b19_5_4 = true := by decide +kernel

def b19_5_5 : Box := (b19_5_2.contract 19 5).bisect.2


def p19_5_5 : Plan := (.split (.split (.leaf (.leaf 320995102)) (.split (.split (.leaf (.leaf 407384416)) (.leaf (.split (.leaf 265605726) (.leaf 474678337)))) (.leaf (.leaf 278153817)))) (.split (.split (.leaf (.leaf 160154946)) (.leaf (.leaf 106925043))) (.leaf (.leaf 194762000))))

theorem h19_5_5 : Box.replay (testDisk 30) 19 5 14 p19_5_5 b19_5_5 = true := by decide +kernel


def p19_5_2 : Plan := .split p19_5_4 p19_5_5

theorem h19_5_2 : Box.replay (testDisk 30) 19 5 14 p19_5_2 b19_5_2 = true := by
  unfold p19_5_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_5_4, h19_5_5⟩

def b19_5_3 : Box := (b19_5_1.contract 19 5).bisect.2

def b19_5_6 : Box := (b19_5_3.contract 19 5).bisect.1


def p19_5_6 : Plan := (.split (.split (.leaf (.leaf 476243484)) (.leaf (.split (.leaf 452572592) (.leaf 524671360)))) (.split (.leaf (.split (.leaf 408634466) (.leaf 514926953))) (.split (.leaf (.leaf 501007312)) (.leaf (.split (.split (.split (.leaf 280896012) (.leaf 406274732)) (.leaf 486321195)) (.leaf 520403864))))))

theorem h19_5_6 : Box.replay (testDisk 30) 19 5 14 p19_5_6 b19_5_6 = true := by decide +kernel

def b19_5_7 : Box := (b19_5_3.contract 19 5).bisect.2

def b19_5_14 : Box := (b19_5_7.contract 19 5).bisect.1


def p19_5_14 : Plan := (.split (.split (.split (.leaf (.leaf 385023576)) (.split (.leaf (.split (.split (.split (.split (.leaf 271593395) (.leaf 335189364)) (.leaf 388196992)) (.leaf 477799404)) (.leaf 513946450))) (.leaf (.leaf 313920981)))) (.split (.leaf (.leaf 403512540)) (.leaf (.split (.leaf 276810780) (.leaf 506625641))))) (.split (.leaf (.leaf 383812482)) (.leaf (.split (.leaf 272235791) (.leaf 498705179)))))

theorem h19_5_14 : Box.replay (testDisk 30) 19 5 14 p19_5_14 b19_5_14 = true := by decide +kernel

def b19_5_15 : Box := (b19_5_7.contract 19 5).bisect.2

def b19_5_30 : Box := (b19_5_15.contract 19 5).bisect.1


def p19_5_30 : Plan := (.split (.leaf (.leaf 505129336)) (.split (.leaf (.split (.leaf 228535053) (.leaf 520960304))) (.leaf (.leaf 509759102))))

theorem h19_5_30 : Box.replay (testDisk 30) 19 5 14 p19_5_30 b19_5_30 = true := by decide +kernel

def b19_5_31 : Box := (b19_5_15.contract 19 5).bisect.2


def p19_5_31 : Plan := (.split (.split (.split (.split (.leaf (.leaf 252497652)) (.split (.leaf (.split (.split (.split (.leaf 168626964) (.leaf 353760168)) (.leaf 479153602)) (.leaf 524992752))) (.leaf (.leaf 532958532)))) (.split (.leaf (.leaf 269466410)) (.split (.split (.leaf (.split (.split (.leaf 173636774) (.leaf 464482390)) (.leaf 519370264))) (.leaf (.split (.leaf 189167261) (.leaf 518215304)))) (.leaf (.leaf 386357840))))) (.leaf (.leaf 265515765))) (.split (.leaf (.leaf 527062174)) (.leaf (.split (.leaf 238260548) (.leaf 543646288)))))

theorem h19_5_31 : Box.replay (testDisk 30) 19 5 14 p19_5_31 b19_5_31 = true := by decide +kernel


def p19_5_15 : Plan := .split p19_5_30 p19_5_31

theorem h19_5_15 : Box.replay (testDisk 30) 19 5 14 p19_5_15 b19_5_15 = true := by
  unfold p19_5_15
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_5_30, h19_5_31⟩


def p19_5_7 : Plan := .split p19_5_14 p19_5_15

theorem h19_5_7 : Box.replay (testDisk 30) 19 5 14 p19_5_7 b19_5_7 = true := by
  unfold p19_5_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_5_14, h19_5_15⟩


def p19_5_3 : Plan := .split p19_5_6 p19_5_7

theorem h19_5_3 : Box.replay (testDisk 30) 19 5 14 p19_5_3 b19_5_3 = true := by
  unfold p19_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_5_6, h19_5_7⟩


def p19_5_1 : Plan := .split p19_5_2 p19_5_3

theorem h19_5_1 : Box.replay (testDisk 30) 19 5 14 p19_5_1 b19_5_1 = true := by
  unfold p19_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h19_5_2, h19_5_3⟩


theorem ok19_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 19 5 (19-5) plan = true :=
  ⟨p19_5_1, h19_5_1⟩

end Borcea.Far.Replay
