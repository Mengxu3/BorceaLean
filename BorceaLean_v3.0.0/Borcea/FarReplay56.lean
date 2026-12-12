import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b54_2_1 : Box := Box.initial 54 2


def p54_2_1 : Plan := (.split (.leaf (.split (.leaf 541587250) (.leaf 681912928))) (.leaf (.leaf 254555392)))

theorem h54_2_1 : Box.replay (testDisk 30) 54 2 52 p54_2_1 b54_2_1 = true := by decide +kernel


theorem ok54_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 2 (54-2) plan = true :=
  ⟨p54_2_1, h54_2_1⟩
def b54_3_1 : Box := Box.initial 54 3


def p54_3_1 : Plan := (.split (.split (.leaf (.leaf 579147854)) (.leaf (.leaf 552156836))) (.leaf (.leaf 333979236)))

theorem h54_3_1 : Box.replay (testDisk 30) 54 3 51 p54_3_1 b54_3_1 = true := by decide +kernel


theorem ok54_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 3 (54-3) plan = true :=
  ⟨p54_3_1, h54_3_1⟩
def b54_4_1 : Box := Box.initial 54 4


def p54_4_1 : Plan := (.split (.leaf (.leaf 351055808)) (.leaf (.leaf 534620926)))

theorem h54_4_1 : Box.replay (testDisk 30) 54 4 50 p54_4_1 b54_4_1 = true := by decide +kernel


theorem ok54_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 4 (54-4) plan = true :=
  ⟨p54_4_1, h54_4_1⟩
def b54_5_1 : Box := Box.initial 54 5


def p54_5_1 : Plan := (.split (.leaf (.leaf 320823351)) (.leaf (.split (.leaf 501166204) (.leaf 575492744))))

theorem h54_5_1 : Box.replay (testDisk 30) 54 5 49 p54_5_1 b54_5_1 = true := by decide +kernel


theorem ok54_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 5 (54-5) plan = true :=
  ⟨p54_5_1, h54_5_1⟩
def b54_6_1 : Box := Box.initial 54 6


def p54_6_1 : Plan := (.split (.leaf (.leaf 501915208)) (.leaf (.leaf 495168524)))

theorem h54_6_1 : Box.replay (testDisk 30) 54 6 48 p54_6_1 b54_6_1 = true := by decide +kernel


theorem ok54_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 6 (54-6) plan = true :=
  ⟨p54_6_1, h54_6_1⟩
def b54_7_1 : Box := Box.initial 54 7


def p54_7_1 : Plan := (.leaf (.leaf 519873038))

theorem h54_7_1 : Box.replay (testDisk 30) 54 7 47 p54_7_1 b54_7_1 = true := by decide +kernel


theorem ok54_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 54 7 (54-7) plan = true :=
  ⟨p54_7_1, h54_7_1⟩
def b55_2_1 : Box := Box.initial 55 2


def p55_2_1 : Plan := (.split (.leaf (.split (.leaf 542961560) (.leaf 682213833))) (.leaf (.leaf 256513244)))

theorem h55_2_1 : Box.replay (testDisk 30) 55 2 53 p55_2_1 b55_2_1 = true := by decide +kernel


theorem ok55_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 2 (55-2) plan = true :=
  ⟨p55_2_1, h55_2_1⟩
def b55_3_1 : Box := Box.initial 55 3


def p55_3_1 : Plan := (.split (.split (.leaf (.leaf 580538445)) (.leaf (.leaf 553659213))) (.leaf (.leaf 338731692)))

theorem h55_3_1 : Box.replay (testDisk 30) 55 3 52 p55_3_1 b55_3_1 = true := by decide +kernel


theorem ok55_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 3 (55-3) plan = true :=
  ⟨p55_3_1, h55_3_1⟩
def b55_4_1 : Box := Box.initial 55 4


def p55_4_1 : Plan := (.split (.leaf (.leaf 360059217)) (.leaf (.leaf 536529846)))

theorem h55_4_1 : Box.replay (testDisk 30) 55 4 51 p55_4_1 b55_4_1 = true := by decide +kernel


theorem ok55_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 4 (55-4) plan = true :=
  ⟨p55_4_1, h55_4_1⟩
def b55_5_1 : Box := Box.initial 55 5


def p55_5_1 : Plan := (.split (.leaf (.leaf 335092846)) (.leaf (.split (.leaf 503474394) (.leaf 576439264))))

theorem h55_5_1 : Box.replay (testDisk 30) 55 5 50 p55_5_1 b55_5_1 = true := by decide +kernel


theorem ok55_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 5 (55-5) plan = true :=
  ⟨p55_5_1, h55_5_1⟩
def b55_6_1 : Box := Box.initial 55 6


def p55_6_1 : Plan := (.split (.leaf (.leaf 503798376)) (.leaf (.leaf 499896064)))

theorem h55_6_1 : Box.replay (testDisk 30) 55 6 49 p55_6_1 b55_6_1 = true := by decide +kernel


theorem ok55_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 6 (55-6) plan = true :=
  ⟨p55_6_1, h55_6_1⟩
def b55_7_1 : Box := Box.initial 55 7


def p55_7_1 : Plan := (.leaf (.leaf 522661382))

theorem h55_7_1 : Box.replay (testDisk 30) 55 7 48 p55_7_1 b55_7_1 = true := by decide +kernel


theorem ok55_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 55 7 (55-7) plan = true :=
  ⟨p55_7_1, h55_7_1⟩
def b56_2_1 : Box := Box.initial 56 2


def p56_2_1 : Plan := (.split (.leaf (.split (.leaf 544064300) (.leaf 682502088))) (.leaf (.leaf 258404304)))

theorem h56_2_1 : Box.replay (testDisk 30) 56 2 54 p56_2_1 b56_2_1 = true := by decide +kernel


theorem ok56_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 2 (56-2) plan = true :=
  ⟨p56_2_1, h56_2_1⟩
def b56_3_1 : Box := Box.initial 56 3


def p56_3_1 : Plan := (.split (.split (.leaf (.leaf 581882332)) (.leaf (.leaf 554930588))) (.leaf (.leaf 343770383)))

theorem h56_3_1 : Box.replay (testDisk 30) 56 3 53 p56_3_1 b56_3_1 = true := by decide +kernel


theorem ok56_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 3 (56-3) plan = true :=
  ⟨p56_3_1, h56_3_1⟩
def b56_4_1 : Box := Box.initial 56 4


def p56_4_1 : Plan := (.split (.leaf (.leaf 367874772)) (.leaf (.leaf 538193068)))

theorem h56_4_1 : Box.replay (testDisk 30) 56 4 52 p56_4_1 b56_4_1 = true := by decide +kernel


theorem ok56_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 4 (56-4) plan = true :=
  ⟨p56_4_1, h56_4_1⟩
def b56_5_1 : Box := Box.initial 56 5


def p56_5_1 : Plan := (.split (.leaf (.leaf 349874520)) (.leaf (.split (.leaf 505513806) (.leaf 577582149))))

theorem h56_5_1 : Box.replay (testDisk 30) 56 5 51 p56_5_1 b56_5_1 = true := by decide +kernel


theorem ok56_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 5 (56-5) plan = true :=
  ⟨p56_5_1, h56_5_1⟩
def b56_6_1 : Box := Box.initial 56 6


def p56_6_1 : Plan := (.split (.leaf (.leaf 505829636)) (.leaf (.leaf 502352220)))

theorem h56_6_1 : Box.replay (testDisk 30) 56 6 50 p56_6_1 b56_6_1 = true := by decide +kernel


theorem ok56_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 6 (56-6) plan = true :=
  ⟨p56_6_1, h56_6_1⟩
def b56_7_1 : Box := Box.initial 56 7


def p56_7_1 : Plan := (.leaf (.leaf 525135522))

theorem h56_7_1 : Box.replay (testDisk 30) 56 7 49 p56_7_1 b56_7_1 = true := by decide +kernel


theorem ok56_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 56 7 (56-7) plan = true :=
  ⟨p56_7_1, h56_7_1⟩

end Borcea.DataRank.Replay
