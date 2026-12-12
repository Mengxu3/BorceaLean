import Borcea.FarPart073_00
import Borcea.FarPart073_01
import Borcea.FarPart073_02
import Borcea.FarPart073_03
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_3_2 : Plan := .split p7_3_4 p7_3_5

theorem h7_3_2 : Box.replay (testDisk 30) 7 3 4 p7_3_2 b7_3_2 = true := by
  unfold p7_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_4, h7_3_5⟩

def p7_3_24 : Plan := .split p7_3_48 p7_3_49

theorem h7_3_24 : Box.replay (testDisk 30) 7 3 4 p7_3_24 b7_3_24 = true := by
  unfold p7_3_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_48, h7_3_49⟩

def p7_3_12 : Plan := .split p7_3_24 p7_3_25

theorem h7_3_12 : Box.replay (testDisk 30) 7 3 4 p7_3_12 b7_3_12 = true := by
  unfold p7_3_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_24, h7_3_25⟩

def p7_3_209 : Plan := .split p7_3_418 p7_3_419

theorem h7_3_209 : Box.replay (testDisk 30) 7 3 4 p7_3_209 b7_3_209 = true := by
  unfold p7_3_209
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_418, h7_3_419⟩


def p7_3_104 : Plan := .split p7_3_208 p7_3_209

theorem h7_3_104 : Box.replay (testDisk 30) 7 3 4 p7_3_104 b7_3_104 = true := by
  unfold p7_3_104
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_208, h7_3_209⟩

def p7_3_422 : Plan := .split p7_3_844 p7_3_845

theorem h7_3_422 : Box.replay (testDisk 30) 7 3 4 p7_3_422 b7_3_422 = true := by
  unfold p7_3_422
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_844, h7_3_845⟩

def p7_3_423 : Plan := .split p7_3_846 p7_3_847

theorem h7_3_423 : Box.replay (testDisk 30) 7 3 4 p7_3_423 b7_3_423 = true := by
  unfold p7_3_423
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_846, h7_3_847⟩


def p7_3_211 : Plan := .split p7_3_422 p7_3_423

theorem h7_3_211 : Box.replay (testDisk 30) 7 3 4 p7_3_211 b7_3_211 = true := by
  unfold p7_3_211
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_422, h7_3_423⟩


def p7_3_105 : Plan := .split p7_3_210 p7_3_211

theorem h7_3_105 : Box.replay (testDisk 30) 7 3 4 p7_3_105 b7_3_105 = true := by
  unfold p7_3_105
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_210, h7_3_211⟩


def p7_3_52 : Plan := .split p7_3_104 p7_3_105

theorem h7_3_52 : Box.replay (testDisk 30) 7 3 4 p7_3_52 b7_3_52 = true := by
  unfold p7_3_52
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_104, h7_3_105⟩

def p7_3_107 : Plan := .split p7_3_214 p7_3_215

theorem h7_3_107 : Box.replay (testDisk 30) 7 3 4 p7_3_107 b7_3_107 = true := by
  unfold p7_3_107
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_214, h7_3_215⟩


def p7_3_53 : Plan := .split p7_3_106 p7_3_107

theorem h7_3_53 : Box.replay (testDisk 30) 7 3 4 p7_3_53 b7_3_53 = true := by
  unfold p7_3_53
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_106, h7_3_107⟩


def p7_3_26 : Plan := .split p7_3_52 p7_3_53

theorem h7_3_26 : Box.replay (testDisk 30) 7 3 4 p7_3_26 b7_3_26 = true := by
  unfold p7_3_26
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_52, h7_3_53⟩

def p7_3_3492 : Plan := .split p7_3_6984 p7_3_6985

theorem h7_3_3492 : Box.replay (testDisk 30) 7 3 4 p7_3_3492 b7_3_3492 = true := by
  unfold p7_3_3492
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_6984, h7_3_6985⟩

def p7_3_1746 : Plan := .split p7_3_3492 p7_3_3493

theorem h7_3_1746 : Box.replay (testDisk 30) 7 3 4 p7_3_1746 b7_3_1746 = true := by
  unfold p7_3_1746
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_3492, h7_3_3493⟩

def p7_3_873 : Plan := .split p7_3_1746 p7_3_1747

theorem h7_3_873 : Box.replay (testDisk 30) 7 3 4 p7_3_873 b7_3_873 = true := by
  unfold p7_3_873
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_1746, h7_3_1747⟩


def p7_3_436 : Plan := .split p7_3_872 p7_3_873

theorem h7_3_436 : Box.replay (testDisk 30) 7 3 4 p7_3_436 b7_3_436 = true := by
  unfold p7_3_436
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_872, h7_3_873⟩

def p7_3_218 : Plan := .split p7_3_436 p7_3_437

theorem h7_3_218 : Box.replay (testDisk 30) 7 3 4 p7_3_218 b7_3_218 = true := by
  unfold p7_3_218
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_436, h7_3_437⟩

def p7_3_109 : Plan := .split p7_3_218 p7_3_219

theorem h7_3_109 : Box.replay (testDisk 30) 7 3 4 p7_3_109 b7_3_109 = true := by
  unfold p7_3_109
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_218, h7_3_219⟩


def p7_3_54 : Plan := .split p7_3_108 p7_3_109

theorem h7_3_54 : Box.replay (testDisk 30) 7 3 4 p7_3_54 b7_3_54 = true := by
  unfold p7_3_54
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_108, h7_3_109⟩

def p7_3_27 : Plan := .split p7_3_54 p7_3_55

theorem h7_3_27 : Box.replay (testDisk 30) 7 3 4 p7_3_27 b7_3_27 = true := by
  unfold p7_3_27
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_54, h7_3_55⟩


def p7_3_13 : Plan := .split p7_3_26 p7_3_27

theorem h7_3_13 : Box.replay (testDisk 30) 7 3 4 p7_3_13 b7_3_13 = true := by
  unfold p7_3_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_26, h7_3_27⟩


def p7_3_6 : Plan := .split p7_3_12 p7_3_13

theorem h7_3_6 : Box.replay (testDisk 30) 7 3 4 p7_3_6 b7_3_6 = true := by
  unfold p7_3_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_12, h7_3_13⟩

def p7_3_3 : Plan := .split p7_3_6 p7_3_7

theorem h7_3_3 : Box.replay (testDisk 30) 7 3 4 p7_3_3 b7_3_3 = true := by
  unfold p7_3_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_6, h7_3_7⟩


def p7_3_1 : Plan := .split p7_3_2 p7_3_3

theorem h7_3_1 : Box.replay (testDisk 30) 7 3 4 p7_3_1 b7_3_1 = true := by
  unfold p7_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_3_2, h7_3_3⟩


theorem ok7_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 7 3 (7-3) plan = true :=
  ⟨p7_3_1, h7_3_1⟩


end Borcea.DataRank.Replay
