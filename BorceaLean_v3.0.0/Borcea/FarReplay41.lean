import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b39_2_1 : Box := Box.initial 39 2


def p39_2_1 : Plan := (.split (.leaf (.split (.split (.split (.leaf 513468307) (.leaf 567163524)) (.leaf 610339860)) (.split (.split (.leaf 674334592) (.leaf 698387312)) (.split (.leaf 718617664) (.split (.leaf 735978428) (.leaf 744204894)))))) (.leaf (.split (.leaf 210544251) (.leaf 384415616))))

theorem h39_2_1 : Box.replay (testDisk 30) 39 2 37 p39_2_1 b39_2_1 = true := by decide +kernel


theorem ok39_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 2 (39-2) plan = true :=
  ⟨p39_2_1, h39_2_1⟩
def b39_3_1 : Box := Box.initial 39 3


def p39_3_1 : Plan := (.split (.split (.leaf (.leaf 549721004)) (.leaf (.leaf 520970001))) (.leaf (.split (.leaf 218419328) (.leaf 412551877))))

theorem h39_3_1 : Box.replay (testDisk 30) 39 3 36 p39_3_1 b39_3_1 = true := by decide +kernel


theorem ok39_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 3 (39-3) plan = true :=
  ⟨p39_3_1, h39_3_1⟩
def b39_4_1 : Box := Box.initial 39 4


def p39_4_1 : Plan := (.split (.split (.leaf (.leaf 525908842)) (.split (.leaf (.leaf 371101914)) (.leaf (.leaf 525867536)))) (.leaf (.split (.split (.leaf 460347356) (.leaf 549592700)) (.split (.leaf 592520522) (.leaf 631139610)))))

theorem h39_4_1 : Box.replay (testDisk 30) 39 4 35 p39_4_1 b39_4_1 = true := by decide +kernel


theorem ok39_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 4 (39-4) plan = true :=
  ⟨p39_4_1, h39_4_1⟩
def b39_5_1 : Box := Box.initial 39 5


def p39_5_1 : Plan := (.split (.split (.leaf (.leaf 462345552)) (.split (.leaf (.leaf 305989396)) (.leaf (.leaf 493620088)))) (.split (.leaf (.leaf 414797738)) (.leaf (.leaf 536352160))))

theorem h39_5_1 : Box.replay (testDisk 30) 39 5 34 p39_5_1 b39_5_1 = true := by decide +kernel


theorem ok39_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 5 (39-5) plan = true :=
  ⟨p39_5_1, h39_5_1⟩
def b39_6_1 : Box := Box.initial 39 6


def p39_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 505584529)) (.leaf (.leaf 394554010))) (.leaf (.split (.split (.leaf 329817644) (.leaf 434975687)) (.leaf 497335968)))) (.split (.split (.leaf (.split (.split (.leaf 391849857) (.leaf 514779632)) (.leaf 546794854))) (.leaf (.leaf 495260007))) (.leaf (.leaf 440216052))))

theorem h39_6_1 : Box.replay (testDisk 30) 39 6 33 p39_6_1 b39_6_1 = true := by decide +kernel


theorem ok39_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 6 (39-6) plan = true :=
  ⟨p39_6_1, h39_6_1⟩
def b39_7_1 : Box := Box.initial 39 7


def p39_7_1 : Plan := (.split (.leaf (.leaf 305412278)) (.leaf (.leaf 498138596)))

theorem h39_7_1 : Box.replay (testDisk 30) 39 7 32 p39_7_1 b39_7_1 = true := by decide +kernel


theorem ok39_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 39 7 (39-7) plan = true :=
  ⟨p39_7_1, h39_7_1⟩
def b40_2_1 : Box := Box.initial 40 2


def p40_2_1 : Plan := (.split (.leaf (.split (.split (.split (.leaf 516106424) (.leaf 569249480)) (.leaf 611555138)) (.split (.leaf 674935285) (.split (.leaf 719024502) (.leaf 736377328))))) (.leaf (.split (.leaf 214822720) (.leaf 386038528))))

theorem h40_2_1 : Box.replay (testDisk 30) 40 2 38 p40_2_1 b40_2_1 = true := by decide +kernel


theorem ok40_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 2 (40-2) plan = true :=
  ⟨p40_2_1, h40_2_1⟩
def b40_3_1 : Box := Box.initial 40 3


def p40_3_1 : Plan := (.split (.split (.leaf (.leaf 552337432)) (.leaf (.leaf 523808338))) (.leaf (.leaf 229493620)))

theorem h40_3_1 : Box.replay (testDisk 30) 40 3 37 p40_3_1 b40_3_1 = true := by decide +kernel


theorem ok40_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 3 (40-3) plan = true :=
  ⟨p40_3_1, h40_3_1⟩
def b40_4_1 : Box := Box.initial 40 4


def p40_4_1 : Plan := (.split (.split (.leaf (.leaf 529002018)) (.split (.leaf (.leaf 384615380)) (.leaf (.leaf 528625331)))) (.leaf (.split (.split (.leaf 472712362) (.leaf 552074391)) (.leaf 594059164))))

theorem h40_4_1 : Box.replay (testDisk 30) 40 4 36 p40_4_1 b40_4_1 = true := by decide +kernel


theorem ok40_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 4 (40-4) plan = true :=
  ⟨p40_4_1, h40_4_1⟩
def b40_5_1 : Box := Box.initial 40 5


def p40_5_1 : Plan := (.split (.split (.leaf (.leaf 479197705)) (.split (.leaf (.leaf 327833035)) (.leaf (.leaf 504571175)))) (.split (.leaf (.leaf 435759411)) (.leaf (.leaf 539859960))))

theorem h40_5_1 : Box.replay (testDisk 30) 40 5 35 p40_5_1 b40_5_1 = true := by decide +kernel


theorem ok40_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 5 (40-5) plan = true :=
  ⟨p40_5_1, h40_5_1⟩
def b40_6_1 : Box := Box.initial 40 6


def p40_6_1 : Plan := (.split (.split (.leaf (.split (.leaf 441820992) (.leaf 519866818))) (.leaf (.leaf 357674384))) (.split (.split (.leaf (.split (.leaf 422675494) (.leaf 548878416))) (.leaf (.leaf 499230868))) (.leaf (.leaf 470509588))))

theorem h40_6_1 : Box.replay (testDisk 30) 40 6 34 p40_6_1 b40_6_1 = true := by decide +kernel


theorem ok40_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 6 (40-6) plan = true :=
  ⟨p40_6_1, h40_6_1⟩
def b40_7_1 : Box := Box.initial 40 7


def p40_7_1 : Plan := (.split (.leaf (.leaf 342027992)) (.leaf (.leaf 504010729)))

theorem h40_7_1 : Box.replay (testDisk 30) 40 7 33 p40_7_1 b40_7_1 = true := by decide +kernel


theorem ok40_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 40 7 (40-7) plan = true :=
  ⟨p40_7_1, h40_7_1⟩
def b41_2_1 : Box := Box.initial 41 2


def p41_2_1 : Plan := (.split (.leaf (.split (.split (.leaf 518611054) (.leaf 612975530)) (.split (.leaf 675508020) (.leaf 719410778)))) (.leaf (.leaf 218471924)))

theorem h41_2_1 : Box.replay (testDisk 30) 41 2 39 p41_2_1 b41_2_1 = true := by decide +kernel


theorem ok41_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 2 (41-2) plan = true :=
  ⟨p41_2_1, h41_2_1⟩
def b41_3_1 : Box := Box.initial 41 3


def p41_3_1 : Plan := (.split (.split (.leaf (.leaf 555068351)) (.leaf (.leaf 526506679))) (.leaf (.leaf 239930742)))

theorem h41_3_1 : Box.replay (testDisk 30) 41 3 38 p41_3_1 b41_3_1 = true := by decide +kernel


theorem ok41_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 3 (41-3) plan = true :=
  ⟨p41_3_1, h41_3_1⟩
def b41_4_1 : Box := Box.initial 41 4


def p41_4_1 : Plan := (.split (.split (.leaf (.leaf 531939776)) (.split (.leaf (.leaf 396249474)) (.leaf (.leaf 531055040)))) (.leaf (.split (.leaf 485067557) (.leaf 595795177))))

theorem h41_4_1 : Box.replay (testDisk 30) 41 4 37 p41_4_1 b41_4_1 = true := by decide +kernel


theorem ok41_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 4 (41-4) plan = true :=
  ⟨p41_4_1, h41_4_1⟩
def b41_5_1 : Box := Box.initial 41 5


def p41_5_1 : Plan := (.split (.split (.leaf (.leaf 494763716)) (.split (.leaf (.leaf 348113108)) (.leaf (.leaf 509265378)))) (.split (.leaf (.leaf 453649312)) (.leaf (.leaf 543272640))))

theorem h41_5_1 : Box.replay (testDisk 30) 41 5 36 p41_5_1 b41_5_1 = true := by decide +kernel


theorem ok41_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 5 (41-5) plan = true :=
  ⟨p41_5_1, h41_5_1⟩
def b41_6_1 : Box := Box.initial 41 6


def p41_6_1 : Plan := (.split (.split (.leaf (.leaf 485800918)) (.leaf (.leaf 385703231))) (.split (.leaf (.split (.split (.split (.leaf 344305527) (.leaf 481145400)) (.leaf 507925249)) (.leaf 537983900))) (.leaf (.leaf 495630395))))

theorem h41_6_1 : Box.replay (testDisk 30) 41 6 35 p41_6_1 b41_6_1 = true := by decide +kernel


theorem ok41_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 6 (41-6) plan = true :=
  ⟨p41_6_1, h41_6_1⟩
def b41_7_1 : Box := Box.initial 41 7


def p41_7_1 : Plan := (.split (.leaf (.leaf 375544239)) (.leaf (.leaf 507287746)))

theorem h41_7_1 : Box.replay (testDisk 30) 41 7 34 p41_7_1 b41_7_1 = true := by decide +kernel


theorem ok41_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 41 7 (41-7) plan = true :=
  ⟨p41_7_1, h41_7_1⟩

end Borcea.DataRank.Replay
