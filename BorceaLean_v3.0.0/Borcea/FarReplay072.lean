import Borcea.FarPart072_00
import Borcea.FarPart072_01
import Borcea.FarPart072_02
import Borcea.FarPart072_03
import Borcea.FarPart072_04
import Borcea.FarPart072_05
import Borcea.FarPart072_06
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_1096 : Plan := .split p7_2_2192 p7_2_2193

theorem h7_2_1096 : Box.replay (testDisk 30) 7 2 5 p7_2_1096 b7_2_1096 = true := by
  unfold p7_2_1096
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_2192, h7_2_2193⟩

def p7_2_4388 : Plan := .split p7_2_8776 p7_2_8777

theorem h7_2_4388 : Box.replay (testDisk 30) 7 2 5 p7_2_4388 b7_2_4388 = true := by
  unfold p7_2_4388
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_8776, h7_2_8777⟩

def p7_2_2194 : Plan := .split p7_2_4388 p7_2_4389

theorem h7_2_2194 : Box.replay (testDisk 30) 7 2 5 p7_2_2194 b7_2_2194 = true := by
  unfold p7_2_2194
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_4388, h7_2_4389⟩

def p7_2_1097 : Plan := .split p7_2_2194 p7_2_2195

theorem h7_2_1097 : Box.replay (testDisk 30) 7 2 5 p7_2_1097 b7_2_1097 = true := by
  unfold p7_2_1097
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_2194, h7_2_2195⟩


def p7_2_548 : Plan := .split p7_2_1096 p7_2_1097

theorem h7_2_548 : Box.replay (testDisk 30) 7 2 5 p7_2_548 b7_2_548 = true := by
  unfold p7_2_548
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_1096, h7_2_1097⟩

def p7_2_549 : Plan := .split p7_2_1098 p7_2_1099

theorem h7_2_549 : Box.replay (testDisk 30) 7 2 5 p7_2_549 b7_2_549 = true := by
  unfold p7_2_549
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_1098, h7_2_1099⟩


def p7_2_274 : Plan := .split p7_2_548 p7_2_549

theorem h7_2_274 : Box.replay (testDisk 30) 7 2 5 p7_2_274 b7_2_274 = true := by
  unfold p7_2_274
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_548, h7_2_549⟩

def p7_2_137 : Plan := .split p7_2_274 p7_2_275

theorem h7_2_137 : Box.replay (testDisk 30) 7 2 5 p7_2_137 b7_2_137 = true := by
  unfold p7_2_137
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_274, h7_2_275⟩


def p7_2_68 : Plan := .split p7_2_136 p7_2_137

theorem h7_2_68 : Box.replay (testDisk 30) 7 2 5 p7_2_68 b7_2_68 = true := by
  unfold p7_2_68
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_136, h7_2_137⟩

def p7_2_34 : Plan := .split p7_2_68 p7_2_69

theorem h7_2_34 : Box.replay (testDisk 30) 7 2 5 p7_2_34 b7_2_34 = true := by
  unfold p7_2_34
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_68, h7_2_69⟩

def p7_2_17 : Plan := .split p7_2_34 p7_2_35

theorem h7_2_17 : Box.replay (testDisk 30) 7 2 5 p7_2_17 b7_2_17 = true := by
  unfold p7_2_17
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_34, h7_2_35⟩


def p7_2_8 : Plan := .split p7_2_16 p7_2_17

theorem h7_2_8 : Box.replay (testDisk 30) 7 2 5 p7_2_8 b7_2_8 = true := by
  unfold p7_2_8
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_16, h7_2_17⟩

def p7_2_4 : Plan := .split p7_2_8 p7_2_9

theorem h7_2_4 : Box.replay (testDisk 30) 7 2 5 p7_2_4 b7_2_4 = true := by
  unfold p7_2_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_8, h7_2_9⟩

def p7_2_2 : Plan := .split p7_2_4 p7_2_5

theorem h7_2_2 : Box.replay (testDisk 30) 7 2 5 p7_2_2 b7_2_2 = true := by
  unfold p7_2_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_4, h7_2_5⟩

def p7_2_24577 : Plan := .split p7_2_49154 p7_2_49155

theorem h7_2_24577 : Box.replay (testDisk 30) 7 2 5 p7_2_24577 b7_2_24577 = true := by
  unfold p7_2_24577
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_49154, h7_2_49155⟩


def p7_2_12288 : Plan := .split p7_2_24576 p7_2_24577

theorem h7_2_12288 : Box.replay (testDisk 30) 7 2 5 p7_2_12288 b7_2_12288 = true := by
  unfold p7_2_12288
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_24576, h7_2_24577⟩

def p7_2_6144 : Plan := .split p7_2_12288 p7_2_12289

theorem h7_2_6144 : Box.replay (testDisk 30) 7 2 5 p7_2_6144 b7_2_6144 = true := by
  unfold p7_2_6144
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_12288, h7_2_12289⟩

def p7_2_3072 : Plan := .split p7_2_6144 p7_2_6145

theorem h7_2_3072 : Box.replay (testDisk 30) 7 2 5 p7_2_3072 b7_2_3072 = true := by
  unfold p7_2_3072
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_6144, h7_2_6145⟩

def p7_2_24584 : Plan := .split p7_2_49168 p7_2_49169

theorem h7_2_24584 : Box.replay (testDisk 30) 7 2 5 p7_2_24584 b7_2_24584 = true := by
  unfold p7_2_24584
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_49168, h7_2_49169⟩

def p7_2_12292 : Plan := .split p7_2_24584 p7_2_24585

theorem h7_2_12292 : Box.replay (testDisk 30) 7 2 5 p7_2_12292 b7_2_12292 = true := by
  unfold p7_2_12292
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_24584, h7_2_24585⟩

def p7_2_6146 : Plan := .split p7_2_12292 p7_2_12293

theorem h7_2_6146 : Box.replay (testDisk 30) 7 2 5 p7_2_6146 b7_2_6146 = true := by
  unfold p7_2_6146
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_12292, h7_2_12293⟩

def p7_2_3073 : Plan := .split p7_2_6146 p7_2_6147

theorem h7_2_3073 : Box.replay (testDisk 30) 7 2 5 p7_2_3073 b7_2_3073 = true := by
  unfold p7_2_3073
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_6146, h7_2_6147⟩


def p7_2_1536 : Plan := .split p7_2_3072 p7_2_3073

theorem h7_2_1536 : Box.replay (testDisk 30) 7 2 5 p7_2_1536 b7_2_1536 = true := by
  unfold p7_2_1536
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_3072, h7_2_3073⟩

def p7_2_768 : Plan := .split p7_2_1536 p7_2_1537

theorem h7_2_768 : Box.replay (testDisk 30) 7 2 5 p7_2_768 b7_2_768 = true := by
  unfold p7_2_768
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_1536, h7_2_1537⟩

def p7_2_769 : Plan := .split p7_2_1538 p7_2_1539

theorem h7_2_769 : Box.replay (testDisk 30) 7 2 5 p7_2_769 b7_2_769 = true := by
  unfold p7_2_769
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_1538, h7_2_1539⟩


def p7_2_384 : Plan := .split p7_2_768 p7_2_769

theorem h7_2_384 : Box.replay (testDisk 30) 7 2 5 p7_2_384 b7_2_384 = true := by
  unfold p7_2_384
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_768, h7_2_769⟩

def p7_2_3080 : Plan := .split p7_2_6160 p7_2_6161

theorem h7_2_3080 : Box.replay (testDisk 30) 7 2 5 p7_2_3080 b7_2_3080 = true := by
  unfold p7_2_3080
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_6160, h7_2_6161⟩

def p7_2_1540 : Plan := .split p7_2_3080 p7_2_3081

theorem h7_2_1540 : Box.replay (testDisk 30) 7 2 5 p7_2_1540 b7_2_1540 = true := by
  unfold p7_2_1540
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_3080, h7_2_3081⟩

def p7_2_770 : Plan := .split p7_2_1540 p7_2_1541

theorem h7_2_770 : Box.replay (testDisk 30) 7 2 5 p7_2_770 b7_2_770 = true := by
  unfold p7_2_770
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_1540, h7_2_1541⟩

def p7_2_385 : Plan := .split p7_2_770 p7_2_771

theorem h7_2_385 : Box.replay (testDisk 30) 7 2 5 p7_2_385 b7_2_385 = true := by
  unfold p7_2_385
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_770, h7_2_771⟩


def p7_2_192 : Plan := .split p7_2_384 p7_2_385

theorem h7_2_192 : Box.replay (testDisk 30) 7 2 5 p7_2_192 b7_2_192 = true := by
  unfold p7_2_192
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_384, h7_2_385⟩

def p7_2_387 : Plan := .split p7_2_774 p7_2_775

theorem h7_2_387 : Box.replay (testDisk 30) 7 2 5 p7_2_387 b7_2_387 = true := by
  unfold p7_2_387
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_774, h7_2_775⟩


def p7_2_193 : Plan := .split p7_2_386 p7_2_387

theorem h7_2_193 : Box.replay (testDisk 30) 7 2 5 p7_2_193 b7_2_193 = true := by
  unfold p7_2_193
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_386, h7_2_387⟩


def p7_2_96 : Plan := .split p7_2_192 p7_2_193

theorem h7_2_96 : Box.replay (testDisk 30) 7 2 5 p7_2_96 b7_2_96 = true := by
  unfold p7_2_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_192, h7_2_193⟩

def p7_2_97 : Plan := .split p7_2_194 p7_2_195

theorem h7_2_97 : Box.replay (testDisk 30) 7 2 5 p7_2_97 b7_2_97 = true := by
  unfold p7_2_97
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_194, h7_2_195⟩


def p7_2_48 : Plan := .split p7_2_96 p7_2_97

theorem h7_2_48 : Box.replay (testDisk 30) 7 2 5 p7_2_48 b7_2_48 = true := by
  unfold p7_2_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_96, h7_2_97⟩

def p7_2_392 : Plan := .split p7_2_784 p7_2_785

theorem h7_2_392 : Box.replay (testDisk 30) 7 2 5 p7_2_392 b7_2_392 = true := by
  unfold p7_2_392
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_784, h7_2_785⟩

def p7_2_196 : Plan := .split p7_2_392 p7_2_393

theorem h7_2_196 : Box.replay (testDisk 30) 7 2 5 p7_2_196 b7_2_196 = true := by
  unfold p7_2_196
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_392, h7_2_393⟩

def p7_2_98 : Plan := .split p7_2_196 p7_2_197

theorem h7_2_98 : Box.replay (testDisk 30) 7 2 5 p7_2_98 b7_2_98 = true := by
  unfold p7_2_98
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_196, h7_2_197⟩

def p7_2_198 : Plan := .split p7_2_396 p7_2_397

theorem h7_2_198 : Box.replay (testDisk 30) 7 2 5 p7_2_198 b7_2_198 = true := by
  unfold p7_2_198
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_396, h7_2_397⟩

def p7_2_99 : Plan := .split p7_2_198 p7_2_199

theorem h7_2_99 : Box.replay (testDisk 30) 7 2 5 p7_2_99 b7_2_99 = true := by
  unfold p7_2_99
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_198, h7_2_199⟩


def p7_2_49 : Plan := .split p7_2_98 p7_2_99

theorem h7_2_49 : Box.replay (testDisk 30) 7 2 5 p7_2_49 b7_2_49 = true := by
  unfold p7_2_49
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_98, h7_2_99⟩


def p7_2_24 : Plan := .split p7_2_48 p7_2_49

theorem h7_2_24 : Box.replay (testDisk 30) 7 2 5 p7_2_24 b7_2_24 = true := by
  unfold p7_2_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_48, h7_2_49⟩

def p7_2_100 : Plan := .split p7_2_200 p7_2_201

theorem h7_2_100 : Box.replay (testDisk 30) 7 2 5 p7_2_100 b7_2_100 = true := by
  unfold p7_2_100
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_200, h7_2_201⟩

def p7_2_50 : Plan := .split p7_2_100 p7_2_101

theorem h7_2_50 : Box.replay (testDisk 30) 7 2 5 p7_2_50 b7_2_50 = true := by
  unfold p7_2_50
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_100, h7_2_101⟩

def p7_2_25 : Plan := .split p7_2_50 p7_2_51

theorem h7_2_25 : Box.replay (testDisk 30) 7 2 5 p7_2_25 b7_2_25 = true := by
  unfold p7_2_25
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_50, h7_2_51⟩


def p7_2_12 : Plan := .split p7_2_24 p7_2_25

theorem h7_2_12 : Box.replay (testDisk 30) 7 2 5 p7_2_12 b7_2_12 = true := by
  unfold p7_2_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_24, h7_2_25⟩

def p7_2_6 : Plan := .split p7_2_12 p7_2_13

theorem h7_2_6 : Box.replay (testDisk 30) 7 2 5 p7_2_6 b7_2_6 = true := by
  unfold p7_2_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_12, h7_2_13⟩

def p7_2_56 : Plan := .split p7_2_112 p7_2_113

theorem h7_2_56 : Box.replay (testDisk 30) 7 2 5 p7_2_56 b7_2_56 = true := by
  unfold p7_2_56
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_112, h7_2_113⟩

def p7_2_28 : Plan := .split p7_2_56 p7_2_57

theorem h7_2_28 : Box.replay (testDisk 30) 7 2 5 p7_2_28 b7_2_28 = true := by
  unfold p7_2_28
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_56, h7_2_57⟩

def p7_2_14 : Plan := .split p7_2_28 p7_2_29

theorem h7_2_14 : Box.replay (testDisk 30) 7 2 5 p7_2_14 b7_2_14 = true := by
  unfold p7_2_14
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_28, h7_2_29⟩

def p7_2_7 : Plan := .split p7_2_14 p7_2_15

theorem h7_2_7 : Box.replay (testDisk 30) 7 2 5 p7_2_7 b7_2_7 = true := by
  unfold p7_2_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_14, h7_2_15⟩


def p7_2_3 : Plan := .split p7_2_6 p7_2_7

theorem h7_2_3 : Box.replay (testDisk 30) 7 2 5 p7_2_3 b7_2_3 = true := by
  unfold p7_2_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_6, h7_2_7⟩


def p7_2_1 : Plan := .split p7_2_2 p7_2_3

theorem h7_2_1 : Box.replay (testDisk 30) 7 2 5 p7_2_1 b7_2_1 = true := by
  unfold p7_2_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h7_2_2, h7_2_3⟩


theorem ok7_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 7 2 (7-2) plan = true :=
  ⟨p7_2_1, h7_2_1⟩


end Borcea.DataRank.Replay
