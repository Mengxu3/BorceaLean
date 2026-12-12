import Borcea.FarPart22_00
import Borcea.FarPart22_01
import Borcea.FarPart22_02
import Borcea.FarPart22_03
import Borcea.FarPart22_04
import Borcea.FarPart22_05
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem ok22_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 22 2 (22-2) plan = true :=
  ⟨p22_2_1, h22_2_1⟩
theorem ok22_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 22 3 (22-3) plan = true :=
  ⟨p22_3_1, h22_3_1⟩
def p22_4_1 : Plan := .split p22_4_2 p22_4_3

theorem h22_4_1 : Box.replay (testDisk 30) 22 4 18 p22_4_1 b22_4_1 = true := by
  unfold p22_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_4_2, h22_4_3⟩


theorem ok22_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 22 4 (22-4) plan = true :=
  ⟨p22_4_1, h22_4_1⟩
def p22_5_9 : Plan := .split p22_5_18 p22_5_19

theorem h22_5_9 : Box.replay (testDisk 30) 22 5 17 p22_5_9 b22_5_9 = true := by
  unfold p22_5_9
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_18, h22_5_19⟩


def p22_5_4 : Plan := .split p22_5_8 p22_5_9

theorem h22_5_4 : Box.replay (testDisk 30) 22 5 17 p22_5_4 b22_5_4 = true := by
  unfold p22_5_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_8, h22_5_9⟩

def p22_5_2 : Plan := .split p22_5_4 p22_5_5

theorem h22_5_2 : Box.replay (testDisk 30) 22 5 17 p22_5_2 b22_5_2 = true := by
  unfold p22_5_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_4, h22_5_5⟩

def p22_5_96 : Plan := .split p22_5_192 p22_5_193

theorem h22_5_96 : Box.replay (testDisk 30) 22 5 17 p22_5_96 b22_5_96 = true := by
  unfold p22_5_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_192, h22_5_193⟩

def p22_5_48 : Plan := .split p22_5_96 p22_5_97

theorem h22_5_48 : Box.replay (testDisk 30) 22 5 17 p22_5_48 b22_5_48 = true := by
  unfold p22_5_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_96, h22_5_97⟩

def p22_5_24 : Plan := .split p22_5_48 p22_5_49

theorem h22_5_24 : Box.replay (testDisk 30) 22 5 17 p22_5_24 b22_5_24 = true := by
  unfold p22_5_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_48, h22_5_49⟩

def p22_5_25 : Plan := .split p22_5_50 p22_5_51

theorem h22_5_25 : Box.replay (testDisk 30) 22 5 17 p22_5_25 b22_5_25 = true := by
  unfold p22_5_25
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_50, h22_5_51⟩


def p22_5_12 : Plan := .split p22_5_24 p22_5_25

theorem h22_5_12 : Box.replay (testDisk 30) 22 5 17 p22_5_12 b22_5_12 = true := by
  unfold p22_5_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_24, h22_5_25⟩

def p22_5_13 : Plan := .split p22_5_26 p22_5_27

theorem h22_5_13 : Box.replay (testDisk 30) 22 5 17 p22_5_13 b22_5_13 = true := by
  unfold p22_5_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_26, h22_5_27⟩


def p22_5_6 : Plan := .split p22_5_12 p22_5_13

theorem h22_5_6 : Box.replay (testDisk 30) 22 5 17 p22_5_6 b22_5_6 = true := by
  unfold p22_5_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_12, h22_5_13⟩

def p22_5_3 : Plan := .split p22_5_6 p22_5_7

theorem h22_5_3 : Box.replay (testDisk 30) 22 5 17 p22_5_3 b22_5_3 = true := by
  unfold p22_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_6, h22_5_7⟩


def p22_5_1 : Plan := .split p22_5_2 p22_5_3

theorem h22_5_1 : Box.replay (testDisk 30) 22 5 17 p22_5_1 b22_5_1 = true := by
  unfold p22_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_5_2, h22_5_3⟩


theorem ok22_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 22 5 (22-5) plan = true :=
  ⟨p22_5_1, h22_5_1⟩
def p22_6_1 : Plan := .split p22_6_2 p22_6_3

theorem h22_6_1 : Box.replay (testDisk 30) 22 6 16 p22_6_1 b22_6_1 = true := by
  unfold p22_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h22_6_2, h22_6_3⟩


theorem ok22_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 22 6 (22-6) plan = true :=
  ⟨p22_6_1, h22_6_1⟩


end Borcea.DataRank.Replay
