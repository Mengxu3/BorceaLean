import Borcea.FarPart23_00
import Borcea.FarPart23_01
import Borcea.FarPart23_02
import Borcea.FarPart23_03
import Borcea.FarPart23_04
import Borcea.FarPart23_05
import Borcea.FarPart23_06
import Borcea.FarPart23_07
import Borcea.FarPart23_08
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem ok23_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 2 (23-2) plan = true :=
  ⟨p23_2_1, h23_2_1⟩
theorem ok23_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 3 (23-3) plan = true :=
  ⟨p23_3_1, h23_3_1⟩
def p23_4_1 : Plan := .split p23_4_2 p23_4_3

theorem h23_4_1 : Box.replay (testDisk 30) 23 4 19 p23_4_1 b23_4_1 = true := by
  unfold p23_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_4_2, h23_4_3⟩


theorem ok23_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 4 (23-4) plan = true :=
  ⟨p23_4_1, h23_4_1⟩
def p23_5_73 : Plan := .split p23_5_146 p23_5_147

theorem h23_5_73 : Box.replay (testDisk 30) 23 5 18 p23_5_73 b23_5_73 = true := by
  unfold p23_5_73
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_146, h23_5_147⟩


def p23_5_36 : Plan := .split p23_5_72 p23_5_73

theorem h23_5_36 : Box.replay (testDisk 30) 23 5 18 p23_5_36 b23_5_36 = true := by
  unfold p23_5_36
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_72, h23_5_73⟩

def p23_5_18 : Plan := .split p23_5_36 p23_5_37

theorem h23_5_18 : Box.replay (testDisk 30) 23 5 18 p23_5_18 b23_5_18 = true := by
  unfold p23_5_18
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_36, h23_5_37⟩

def p23_5_9 : Plan := .split p23_5_18 p23_5_19

theorem h23_5_9 : Box.replay (testDisk 30) 23 5 18 p23_5_9 b23_5_9 = true := by
  unfold p23_5_9
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_18, h23_5_19⟩


def p23_5_4 : Plan := .split p23_5_8 p23_5_9

theorem h23_5_4 : Box.replay (testDisk 30) 23 5 18 p23_5_4 b23_5_4 = true := by
  unfold p23_5_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_8, h23_5_9⟩

def p23_5_2 : Plan := .split p23_5_4 p23_5_5

theorem h23_5_2 : Box.replay (testDisk 30) 23 5 18 p23_5_2 b23_5_2 = true := by
  unfold p23_5_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_4, h23_5_5⟩

def p23_5_96 : Plan := .split p23_5_192 p23_5_193

theorem h23_5_96 : Box.replay (testDisk 30) 23 5 18 p23_5_96 b23_5_96 = true := by
  unfold p23_5_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_192, h23_5_193⟩

def p23_5_48 : Plan := .split p23_5_96 p23_5_97

theorem h23_5_48 : Box.replay (testDisk 30) 23 5 18 p23_5_48 b23_5_48 = true := by
  unfold p23_5_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_96, h23_5_97⟩

def p23_5_24 : Plan := .split p23_5_48 p23_5_49

theorem h23_5_24 : Box.replay (testDisk 30) 23 5 18 p23_5_24 b23_5_24 = true := by
  unfold p23_5_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_48, h23_5_49⟩

def p23_5_50 : Plan := .split p23_5_100 p23_5_101

theorem h23_5_50 : Box.replay (testDisk 30) 23 5 18 p23_5_50 b23_5_50 = true := by
  unfold p23_5_50
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_100, h23_5_101⟩

def p23_5_25 : Plan := .split p23_5_50 p23_5_51

theorem h23_5_25 : Box.replay (testDisk 30) 23 5 18 p23_5_25 b23_5_25 = true := by
  unfold p23_5_25
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_50, h23_5_51⟩


def p23_5_12 : Plan := .split p23_5_24 p23_5_25

theorem h23_5_12 : Box.replay (testDisk 30) 23 5 18 p23_5_12 b23_5_12 = true := by
  unfold p23_5_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_24, h23_5_25⟩

def p23_5_6 : Plan := .split p23_5_12 p23_5_13

theorem h23_5_6 : Box.replay (testDisk 30) 23 5 18 p23_5_6 b23_5_6 = true := by
  unfold p23_5_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_12, h23_5_13⟩

def p23_5_3 : Plan := .split p23_5_6 p23_5_7

theorem h23_5_3 : Box.replay (testDisk 30) 23 5 18 p23_5_3 b23_5_3 = true := by
  unfold p23_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_6, h23_5_7⟩


def p23_5_1 : Plan := .split p23_5_2 p23_5_3

theorem h23_5_1 : Box.replay (testDisk 30) 23 5 18 p23_5_1 b23_5_1 = true := by
  unfold p23_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_5_2, h23_5_3⟩


theorem ok23_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 5 (23-5) plan = true :=
  ⟨p23_5_1, h23_5_1⟩
def p23_6_15 : Plan := .split p23_6_30 p23_6_31

theorem h23_6_15 : Box.replay (testDisk 30) 23 6 17 p23_6_15 b23_6_15 = true := by
  unfold p23_6_15
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_6_30, h23_6_31⟩


def p23_6_7 : Plan := .split p23_6_14 p23_6_15

theorem h23_6_7 : Box.replay (testDisk 30) 23 6 17 p23_6_7 b23_6_7 = true := by
  unfold p23_6_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_6_14, h23_6_15⟩


def p23_6_3 : Plan := .split p23_6_6 p23_6_7

theorem h23_6_3 : Box.replay (testDisk 30) 23 6 17 p23_6_3 b23_6_3 = true := by
  unfold p23_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_6_6, h23_6_7⟩


def p23_6_1 : Plan := .split p23_6_2 p23_6_3

theorem h23_6_1 : Box.replay (testDisk 30) 23 6 17 p23_6_1 b23_6_1 = true := by
  unfold p23_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h23_6_2, h23_6_3⟩


theorem ok23_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 6 (23-6) plan = true :=
  ⟨p23_6_1, h23_6_1⟩
theorem ok23_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 23 7 (23-7) plan = true :=
  ⟨p23_7_1, h23_7_1⟩


end Borcea.DataRank.Replay
