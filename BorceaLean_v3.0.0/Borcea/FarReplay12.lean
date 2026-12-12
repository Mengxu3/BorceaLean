import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b12_2_1 : Box := Box.initial 12 2


def p12_2_1 : Plan := (.split (.split (.leaf (.split (.leaf 381753646) (.leaf 516459498))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 352660423) (.leaf 398803787)) (.leaf 439555126)) (.leaf 505657008)) (.leaf 599524512))) (.split (.split (.leaf (.leaf 543163514)) (.leaf (.leaf 726158634))) (.leaf (.leaf 630754494)))) (.split (.leaf (.leaf 443536999)) (.leaf (.leaf 572832425))))) (.split (.leaf (.leaf 158874672)) (.leaf (.split (.split (.leaf 360221833) (.leaf 450623930)) (.leaf 518280558)))))

theorem h12_2_1 : Box.replay (testDisk 30) 12 2 10 p12_2_1 b12_2_1 = true := by decide +kernel


theorem ok12_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 12 2 (12-2) plan = true :=
  ⟨p12_2_1, h12_2_1⟩
def b12_3_1 : Box := Box.initial 12 3

def b12_3_2 : Box := (b12_3_1.contract 12 3).bisect.1

def b12_3_4 : Box := (b12_3_2.contract 12 3).bisect.1

def b12_3_8 : Box := (b12_3_4.contract 12 3).bisect.1


def p12_3_8 : Plan := (.split (.split (.leaf (.leaf 351301730)) (.split (.split (.split (.leaf (.leaf 405276100)) (.split (.split (.leaf (.split (.split (.leaf 416235104) (.leaf 500287763)) (.leaf 534540444))) (.leaf (.split (.leaf 426823196) (.leaf 538514324)))) (.leaf (.leaf 505462590)))) (.split (.leaf (.leaf 324662237)) (.leaf (.split (.leaf 381078360) (.leaf 524829245))))) (.leaf (.leaf 440564713)))) (.split (.leaf (.split (.leaf 161541452) (.leaf 294855215))) (.split (.split (.split (.leaf (.leaf 335832004)) (.leaf (.leaf 407410096))) (.leaf (.leaf 354205700))) (.leaf (.split (.split (.leaf 328973032) (.leaf 429734523)) (.leaf 501469207))))))

theorem h12_3_8 : Box.replay (testDisk 30) 12 3 9 p12_3_8 b12_3_8 = true := by decide +kernel

def b12_3_9 : Box := (b12_3_4.contract 12 3).bisect.2


def p12_3_9 : Plan := (.split (.leaf (.split (.leaf 448187086) (.leaf 560730490))) (.split (.leaf (.leaf 375044876)) (.leaf (.split (.leaf 305896666) (.leaf 478786868)))))

theorem h12_3_9 : Box.replay (testDisk 30) 12 3 9 p12_3_9 b12_3_9 = true := by decide +kernel


def p12_3_4 : Plan := .split p12_3_8 p12_3_9

theorem h12_3_4 : Box.replay (testDisk 30) 12 3 9 p12_3_4 b12_3_4 = true := by
  unfold p12_3_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_8, h12_3_9⟩

def b12_3_5 : Box := (b12_3_2.contract 12 3).bisect.2

def b12_3_10 : Box := (b12_3_5.contract 12 3).bisect.1

def b12_3_20 : Box := (b12_3_10.contract 12 3).bisect.1

def b12_3_40 : Box := (b12_3_20.contract 12 3).bisect.1

def b12_3_80 : Box := (b12_3_40.contract 12 3).bisect.1


def p12_3_80 : Plan := (.split (.split (.leaf (.split (.split (.leaf 426240200) (.leaf 519192572)) (.split (.leaf 560821302) (.leaf 596860484)))) (.split (.split (.split (.leaf (.split (.leaf 422526381) (.leaf 581808320))) (.leaf (.split (.leaf 409256424) (.leaf 599061787)))) (.leaf (.split (.split (.leaf 398881892) (.leaf 536654760)) (.leaf 591586664)))) (.leaf (.split (.split (.leaf 380426128) (.leaf 536510248)) (.leaf 588181166))))) (.split (.leaf (.split (.leaf 448118979) (.leaf 565470310))) (.leaf (.leaf 498909944))))

theorem h12_3_80 : Box.replay (testDisk 30) 12 3 9 p12_3_80 b12_3_80 = true := by decide +kernel

def b12_3_81 : Box := (b12_3_40.contract 12 3).bisect.2


def p12_3_81 : Plan := (.split (.split (.leaf (.leaf 503824800)) (.leaf (.split (.split (.leaf 391500448) (.leaf 536293534)) (.leaf 585643042)))) (.split (.leaf (.leaf 467487817)) (.leaf (.leaf 410068988))))

theorem h12_3_81 : Box.replay (testDisk 30) 12 3 9 p12_3_81 b12_3_81 = true := by decide +kernel


def p12_3_40 : Plan := .split p12_3_80 p12_3_81

theorem h12_3_40 : Box.replay (testDisk 30) 12 3 9 p12_3_40 b12_3_40 = true := by
  unfold p12_3_40
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_80, h12_3_81⟩

def b12_3_41 : Box := (b12_3_20.contract 12 3).bisect.2


def p12_3_41 : Plan := (.split (.split (.leaf (.split (.leaf 507747248) (.leaf 668799600))) (.leaf (.split (.split (.leaf 394193813) (.leaf 560198312)) (.leaf 630643343)))) (.split (.split (.split (.leaf (.split (.split (.split (.leaf 284752652) (.leaf 430838832)) (.leaf 524416932)) (.leaf 593763680))) (.leaf (.split (.split (.leaf 305539295) (.leaf 524147946)) (.leaf 592267486)))) (.leaf (.leaf 539871187))) (.leaf (.leaf 550931100))))

theorem h12_3_41 : Box.replay (testDisk 30) 12 3 9 p12_3_41 b12_3_41 = true := by decide +kernel


def p12_3_20 : Plan := .split p12_3_40 p12_3_41

theorem h12_3_20 : Box.replay (testDisk 30) 12 3 9 p12_3_20 b12_3_20 = true := by
  unfold p12_3_20
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_40, h12_3_41⟩

def b12_3_21 : Box := (b12_3_10.contract 12 3).bisect.2


def p12_3_21 : Plan := (.split (.leaf (.leaf 534693382)) (.leaf (.split (.leaf 377198032) (.leaf 564662712))))

theorem h12_3_21 : Box.replay (testDisk 30) 12 3 9 p12_3_21 b12_3_21 = true := by decide +kernel


def p12_3_10 : Plan := .split p12_3_20 p12_3_21

theorem h12_3_10 : Box.replay (testDisk 30) 12 3 9 p12_3_10 b12_3_10 = true := by
  unfold p12_3_10
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_20, h12_3_21⟩

def b12_3_11 : Box := (b12_3_5.contract 12 3).bisect.2

def b12_3_22 : Box := (b12_3_11.contract 12 3).bisect.1

def b12_3_44 : Box := (b12_3_22.contract 12 3).bisect.1


def p12_3_44 : Plan := (.split (.split (.split (.leaf (.leaf 474630937)) (.leaf (.split (.split (.split (.leaf 303378407) (.leaf 419827706)) (.leaf 501611254)) (.leaf 578119963)))) (.split (.leaf (.leaf 430910598)) (.leaf (.split (.leaf 348729212) (.leaf 578611316))))) (.split (.leaf (.split (.split (.split (.leaf 364122063) (.leaf 454509966)) (.leaf 519670031)) (.leaf 582909504))) (.split (.leaf (.leaf 433240892)) (.leaf (.leaf 369423238)))))

theorem h12_3_44 : Box.replay (testDisk 30) 12 3 9 p12_3_44 b12_3_44 = true := by decide +kernel

def b12_3_45 : Box := (b12_3_22.contract 12 3).bisect.2


def p12_3_45 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 295541847) (.leaf 529614748)) (.leaf 599412928))) (.leaf (.leaf 581941680))) (.leaf (.leaf 581366618))) (.split (.split (.leaf (.split (.split (.leaf 288026419) (.leaf 516553761)) (.leaf 593060015))) (.leaf (.leaf 566768712))) (.leaf (.leaf 564057442))))

theorem h12_3_45 : Box.replay (testDisk 30) 12 3 9 p12_3_45 b12_3_45 = true := by decide +kernel


def p12_3_22 : Plan := .split p12_3_44 p12_3_45

theorem h12_3_22 : Box.replay (testDisk 30) 12 3 9 p12_3_22 b12_3_22 = true := by
  unfold p12_3_22
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_44, h12_3_45⟩

def b12_3_23 : Box := (b12_3_11.contract 12 3).bisect.2


def p12_3_23 : Plan := (.split (.leaf (.leaf 406729234)) (.leaf (.split (.leaf 309426308) (.leaf 550608400))))

theorem h12_3_23 : Box.replay (testDisk 30) 12 3 9 p12_3_23 b12_3_23 = true := by decide +kernel


def p12_3_11 : Plan := .split p12_3_22 p12_3_23

theorem h12_3_11 : Box.replay (testDisk 30) 12 3 9 p12_3_11 b12_3_11 = true := by
  unfold p12_3_11
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_22, h12_3_23⟩


def p12_3_5 : Plan := .split p12_3_10 p12_3_11

theorem h12_3_5 : Box.replay (testDisk 30) 12 3 9 p12_3_5 b12_3_5 = true := by
  unfold p12_3_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_10, h12_3_11⟩


def p12_3_2 : Plan := .split p12_3_4 p12_3_5

theorem h12_3_2 : Box.replay (testDisk 30) 12 3 9 p12_3_2 b12_3_2 = true := by
  unfold p12_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_4, h12_3_5⟩

def b12_3_3 : Box := (b12_3_1.contract 12 3).bisect.2


def p12_3_3 : Plan := (.split (.split (.split (.leaf (.leaf 167974322)) (.leaf (.leaf 301004304))) (.leaf (.leaf 219819128))) (.split (.split (.leaf (.leaf 210321190)) (.leaf (.leaf 280501468))) (.leaf (.leaf 171016226))))

theorem h12_3_3 : Box.replay (testDisk 30) 12 3 9 p12_3_3 b12_3_3 = true := by decide +kernel


def p12_3_1 : Plan := .split p12_3_2 p12_3_3

theorem h12_3_1 : Box.replay (testDisk 30) 12 3 9 p12_3_1 b12_3_1 = true := by
  unfold p12_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_3_2, h12_3_3⟩


theorem ok12_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 12 3 (12-3) plan = true :=
  ⟨p12_3_1, h12_3_1⟩
def b12_4_1 : Box := Box.initial 12 4

def b12_4_2 : Box := (b12_4_1.contract 12 4).bisect.1


def p12_4_2 : Plan := (.split (.split (.split (.split (.leaf (.leaf 57114153)) (.split (.leaf (.leaf 133400490)) (.leaf (.leaf 165538920)))) (.leaf (.leaf 66619168))) (.split (.leaf (.split (.leaf 121606985) (.leaf 268863824))) (.split (.leaf (.leaf 76662164)) (.leaf (.leaf 123571607))))) (.split (.leaf (.split (.split (.split (.leaf 176018723) (.leaf 237182126)) (.leaf 286956800)) (.leaf 376984120))) (.split (.leaf (.split (.split (.split (.leaf 151033639) (.leaf 209242386)) (.leaf 260096128)) (.leaf 346544361))) (.split (.leaf (.leaf 450603952)) (.leaf (.split (.leaf 201493320) (.leaf 425374308)))))))

theorem h12_4_2 : Box.replay (testDisk 30) 12 4 8 p12_4_2 b12_4_2 = true := by decide +kernel

def b12_4_3 : Box := (b12_4_1.contract 12 4).bisect.2

def b12_4_6 : Box := (b12_4_3.contract 12 4).bisect.1

def b12_4_12 : Box := (b12_4_6.contract 12 4).bisect.1


def p12_4_12 : Plan := (.split (.split (.leaf (.leaf 87475739)) (.split (.split (.split (.leaf (.leaf 175495226)) (.leaf (.leaf 174247636))) (.leaf (.split (.split (.leaf 154236071) (.leaf 257053600)) (.leaf 341915088)))) (.split (.leaf (.leaf 120329081)) (.split (.leaf (.leaf 131011369)) (.leaf (.leaf 154436460)))))) (.split (.leaf (.leaf 115957360)) (.split (.leaf (.leaf 167148160)) (.split (.split (.leaf (.leaf 116318212)) (.leaf (.leaf 136977184))) (.split (.leaf (.leaf 96112274)) (.leaf (.leaf 117953916)))))))

theorem h12_4_12 : Box.replay (testDisk 30) 12 4 8 p12_4_12 b12_4_12 = true := by decide +kernel

def b12_4_13 : Box := (b12_4_6.contract 12 4).bisect.2


def p12_4_13 : Plan := (.split (.split (.leaf (.leaf 48177665)) (.leaf (.leaf 292302140))) (.split (.split (.split (.leaf (.split (.split (.leaf 28854400) (.leaf 84279040)) (.leaf 140510208))) (.split (.leaf (.leaf 42263548)) (.leaf (.leaf 65111056)))) (.split (.leaf (.leaf 360831478)) (.split (.leaf (.leaf 32335736)) (.leaf (.leaf 494012760))))) (.split (.leaf (.leaf 392735680)) (.split (.leaf (.leaf 90373622)) (.leaf (.leaf 500907815))))))

theorem h12_4_13 : Box.replay (testDisk 30) 12 4 8 p12_4_13 b12_4_13 = true := by decide +kernel


def p12_4_6 : Plan := .split p12_4_12 p12_4_13

theorem h12_4_6 : Box.replay (testDisk 30) 12 4 8 p12_4_6 b12_4_6 = true := by
  unfold p12_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_4_12, h12_4_13⟩

def b12_4_7 : Box := (b12_4_3.contract 12 4).bisect.2


def p12_4_7 : Plan := (.split (.split (.split (.leaf (.split (.leaf 187026912) (.leaf 414557276))) (.leaf (.split (.split (.leaf 165406366) (.leaf 297527136)) (.leaf 397891120)))) (.leaf (.leaf 359617248))) (.split (.split (.split (.split (.leaf (.leaf 163377600)) (.leaf (.split (.leaf 182374503) (.leaf 425000114)))) (.split (.leaf (.split (.leaf 143978072) (.leaf 361179677))) (.leaf (.split (.leaf 164124673) (.leaf 407460411))))) (.split (.leaf (.leaf 418179639)) (.split (.leaf (.leaf 142061264)) (.leaf (.leaf 507353928))))) (.split (.leaf (.leaf 441765292)) (.split (.leaf (.split (.leaf 183871864) (.leaf 449725331))) (.leaf (.leaf 512913555))))))

theorem h12_4_7 : Box.replay (testDisk 30) 12 4 8 p12_4_7 b12_4_7 = true := by decide +kernel


def p12_4_3 : Plan := .split p12_4_6 p12_4_7

theorem h12_4_3 : Box.replay (testDisk 30) 12 4 8 p12_4_3 b12_4_3 = true := by
  unfold p12_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_4_6, h12_4_7⟩


def p12_4_1 : Plan := .split p12_4_2 p12_4_3

theorem h12_4_1 : Box.replay (testDisk 30) 12 4 8 p12_4_1 b12_4_1 = true := by
  unfold p12_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h12_4_2, h12_4_3⟩


theorem ok12_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 12 4 (12-4) plan = true :=
  ⟨p12_4_1, h12_4_1⟩

end Borcea.Far.Replay
