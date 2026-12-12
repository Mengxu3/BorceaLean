import Borcea.FarPart29_00
import Borcea.FarPart29_01
import Borcea.FarPart29_02
import Borcea.FarPart29_03
import Borcea.FarPart29_04
import Borcea.FarPart29_05
import Borcea.FarPart29_06
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem ok29_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 2 (29-2) plan = true :=
  ⟨p29_2_1, h29_2_1⟩
theorem ok29_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 3 (29-3) plan = true :=
  ⟨p29_3_1, h29_3_1⟩
theorem ok29_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 4 (29-4) plan = true :=
  ⟨p29_4_1, h29_4_1⟩
theorem ok29_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 5 (29-5) plan = true :=
  ⟨p29_5_1, h29_5_1⟩
def p29_6_2 : Plan := .split p29_6_4 p29_6_5

theorem h29_6_2 : Box.replay (testDisk 30) 29 6 23 p29_6_2 b29_6_2 = true := by
  unfold p29_6_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_6_4, h29_6_5⟩

def p29_6_6 : Plan := .split p29_6_12 p29_6_13

theorem h29_6_6 : Box.replay (testDisk 30) 29 6 23 p29_6_6 b29_6_6 = true := by
  unfold p29_6_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_6_12, h29_6_13⟩

def p29_6_3 : Plan := .split p29_6_6 p29_6_7

theorem h29_6_3 : Box.replay (testDisk 30) 29 6 23 p29_6_3 b29_6_3 = true := by
  unfold p29_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_6_6, h29_6_7⟩


def p29_6_1 : Plan := .split p29_6_2 p29_6_3

theorem h29_6_1 : Box.replay (testDisk 30) 29 6 23 p29_6_1 b29_6_1 = true := by
  unfold p29_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_6_2, h29_6_3⟩


theorem ok29_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 6 (29-6) plan = true :=
  ⟨p29_6_1, h29_6_1⟩
def p29_7_6 : Plan := .split p29_7_12 p29_7_13

theorem h29_7_6 : Box.replay (testDisk 30) 29 7 22 p29_7_6 b29_7_6 = true := by
  unfold p29_7_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_12, h29_7_13⟩

def p29_7_116 : Plan := .split p29_7_232 p29_7_233

theorem h29_7_116 : Box.replay (testDisk 30) 29 7 22 p29_7_116 b29_7_116 = true := by
  unfold p29_7_116
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_232, h29_7_233⟩

def p29_7_58 : Plan := .split p29_7_116 p29_7_117

theorem h29_7_58 : Box.replay (testDisk 30) 29 7 22 p29_7_58 b29_7_58 = true := by
  unfold p29_7_58
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_116, h29_7_117⟩

def p29_7_59 : Plan := .split p29_7_118 p29_7_119

theorem h29_7_59 : Box.replay (testDisk 30) 29 7 22 p29_7_59 b29_7_59 = true := by
  unfold p29_7_59
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_118, h29_7_119⟩


def p29_7_29 : Plan := .split p29_7_58 p29_7_59

theorem h29_7_29 : Box.replay (testDisk 30) 29 7 22 p29_7_29 b29_7_29 = true := by
  unfold p29_7_29
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_58, h29_7_59⟩


def p29_7_14 : Plan := .split p29_7_28 p29_7_29

theorem h29_7_14 : Box.replay (testDisk 30) 29 7 22 p29_7_14 b29_7_14 = true := by
  unfold p29_7_14
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_28, h29_7_29⟩

def p29_7_7 : Plan := .split p29_7_14 p29_7_15

theorem h29_7_7 : Box.replay (testDisk 30) 29 7 22 p29_7_7 b29_7_7 = true := by
  unfold p29_7_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_14, h29_7_15⟩


def p29_7_3 : Plan := .split p29_7_6 p29_7_7

theorem h29_7_3 : Box.replay (testDisk 30) 29 7 22 p29_7_3 b29_7_3 = true := by
  unfold p29_7_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_6, h29_7_7⟩


def p29_7_1 : Plan := .split p29_7_2 p29_7_3

theorem h29_7_1 : Box.replay (testDisk 30) 29 7 22 p29_7_1 b29_7_1 = true := by
  unfold p29_7_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h29_7_2, h29_7_3⟩


theorem ok29_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 29 7 (29-7) plan = true :=
  ⟨p29_7_1, h29_7_1⟩


end Borcea.DataRank.Replay
