import Borcea.FarPart062_00
import Borcea.FarPart062_01
import Borcea.FarPart062_02
import Borcea.FarPart062_03
import Borcea.FarPart062_04
import Borcea.FarPart062_05
import Borcea.FarPart062_06
import Borcea.FarPart062_07
import Borcea.FarPart062_08
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_2084 : Plan := .split p6_2_4168 p6_2_4169

theorem h6_2_2084 : Box.replay (testDisk 30) 6 2 4 p6_2_2084 b6_2_2084 = true := by
  unfold p6_2_2084
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4168, h6_2_4169⟩

def p6_2_1042 : Plan := .split p6_2_2084 p6_2_2085

theorem h6_2_1042 : Box.replay (testDisk 30) 6 2 4 p6_2_1042 b6_2_1042 = true := by
  unfold p6_2_1042
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2084, h6_2_2085⟩

def p6_2_521 : Plan := .split p6_2_1042 p6_2_1043

theorem h6_2_521 : Box.replay (testDisk 30) 6 2 4 p6_2_521 b6_2_521 = true := by
  unfold p6_2_521
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1042, h6_2_1043⟩


def p6_2_260 : Plan := .split p6_2_520 p6_2_521

theorem h6_2_260 : Box.replay (testDisk 30) 6 2 4 p6_2_260 b6_2_260 = true := by
  unfold p6_2_260
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_520, h6_2_521⟩

def p6_2_523 : Plan := .split p6_2_1046 p6_2_1047

theorem h6_2_523 : Box.replay (testDisk 30) 6 2 4 p6_2_523 b6_2_523 = true := by
  unfold p6_2_523
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1046, h6_2_1047⟩


def p6_2_261 : Plan := .split p6_2_522 p6_2_523

theorem h6_2_261 : Box.replay (testDisk 30) 6 2 4 p6_2_261 b6_2_261 = true := by
  unfold p6_2_261
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_522, h6_2_523⟩


def p6_2_130 : Plan := .split p6_2_260 p6_2_261

theorem h6_2_130 : Box.replay (testDisk 30) 6 2 4 p6_2_130 b6_2_130 = true := by
  unfold p6_2_130
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_260, h6_2_261⟩

def p6_2_65 : Plan := .split p6_2_130 p6_2_131

theorem h6_2_65 : Box.replay (testDisk 30) 6 2 4 p6_2_65 b6_2_65 = true := by
  unfold p6_2_65
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_130, h6_2_131⟩


def p6_2_32 : Plan := .split p6_2_64 p6_2_65

theorem h6_2_32 : Box.replay (testDisk 30) 6 2 4 p6_2_32 b6_2_32 = true := by
  unfold p6_2_32
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_64, h6_2_65⟩

def p6_2_134 : Plan := .split p6_2_268 p6_2_269

theorem h6_2_134 : Box.replay (testDisk 30) 6 2 4 p6_2_134 b6_2_134 = true := by
  unfold p6_2_134
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_268, h6_2_269⟩

def p6_2_67 : Plan := .split p6_2_134 p6_2_135

theorem h6_2_67 : Box.replay (testDisk 30) 6 2 4 p6_2_67 b6_2_67 = true := by
  unfold p6_2_67
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_134, h6_2_135⟩


def p6_2_33 : Plan := .split p6_2_66 p6_2_67

theorem h6_2_33 : Box.replay (testDisk 30) 6 2 4 p6_2_33 b6_2_33 = true := by
  unfold p6_2_33
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_66, h6_2_67⟩


def p6_2_16 : Plan := .split p6_2_32 p6_2_33

theorem h6_2_16 : Box.replay (testDisk 30) 6 2 4 p6_2_16 b6_2_16 = true := by
  unfold p6_2_16
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_32, h6_2_33⟩

def p6_2_8 : Plan := .split p6_2_16 p6_2_17

theorem h6_2_8 : Box.replay (testDisk 30) 6 2 4 p6_2_8 b6_2_8 = true := by
  unfold p6_2_8
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_16, h6_2_17⟩

def p6_2_9216 : Plan := .split p6_2_18432 p6_2_18433

theorem h6_2_9216 : Box.replay (testDisk 30) 6 2 4 p6_2_9216 b6_2_9216 = true := by
  unfold p6_2_9216
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_18432, h6_2_18433⟩

def p6_2_73736 : Plan := .split p6_2_147472 p6_2_147473

theorem h6_2_73736 : Box.replay (testDisk 30) 6 2 4 p6_2_73736 b6_2_73736 = true := by
  unfold p6_2_73736
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_147472, h6_2_147473⟩

def p6_2_36868 : Plan := .split p6_2_73736 p6_2_73737

theorem h6_2_36868 : Box.replay (testDisk 30) 6 2 4 p6_2_36868 b6_2_36868 = true := by
  unfold p6_2_36868
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_73736, h6_2_73737⟩

def p6_2_18434 : Plan := .split p6_2_36868 p6_2_36869

theorem h6_2_18434 : Box.replay (testDisk 30) 6 2 4 p6_2_18434 b6_2_18434 = true := by
  unfold p6_2_18434
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_36868, h6_2_36869⟩

def p6_2_9217 : Plan := .split p6_2_18434 p6_2_18435

theorem h6_2_9217 : Box.replay (testDisk 30) 6 2 4 p6_2_9217 b6_2_9217 = true := by
  unfold p6_2_9217
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_18434, h6_2_18435⟩


def p6_2_4608 : Plan := .split p6_2_9216 p6_2_9217

theorem h6_2_4608 : Box.replay (testDisk 30) 6 2 4 p6_2_4608 b6_2_4608 = true := by
  unfold p6_2_4608
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_9216, h6_2_9217⟩

def p6_2_2304 : Plan := .split p6_2_4608 p6_2_4609

theorem h6_2_2304 : Box.replay (testDisk 30) 6 2 4 p6_2_2304 b6_2_2304 = true := by
  unfold p6_2_2304
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4608, h6_2_4609⟩

def p6_2_2305 : Plan := .split p6_2_4610 p6_2_4611

theorem h6_2_2305 : Box.replay (testDisk 30) 6 2 4 p6_2_2305 b6_2_2305 = true := by
  unfold p6_2_2305
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4610, h6_2_4611⟩


def p6_2_1152 : Plan := .split p6_2_2304 p6_2_2305

theorem h6_2_1152 : Box.replay (testDisk 30) 6 2 4 p6_2_1152 b6_2_1152 = true := by
  unfold p6_2_1152
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2304, h6_2_2305⟩

def p6_2_4612 : Plan := .split p6_2_9224 p6_2_9225

theorem h6_2_4612 : Box.replay (testDisk 30) 6 2 4 p6_2_4612 b6_2_4612 = true := by
  unfold p6_2_4612
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_9224, h6_2_9225⟩

def p6_2_2306 : Plan := .split p6_2_4612 p6_2_4613

theorem h6_2_2306 : Box.replay (testDisk 30) 6 2 4 p6_2_2306 b6_2_2306 = true := by
  unfold p6_2_2306
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4612, h6_2_4613⟩

def p6_2_1153 : Plan := .split p6_2_2306 p6_2_2307

theorem h6_2_1153 : Box.replay (testDisk 30) 6 2 4 p6_2_1153 b6_2_1153 = true := by
  unfold p6_2_1153
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2306, h6_2_2307⟩


def p6_2_576 : Plan := .split p6_2_1152 p6_2_1153

theorem h6_2_576 : Box.replay (testDisk 30) 6 2 4 p6_2_576 b6_2_576 = true := by
  unfold p6_2_576
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1152, h6_2_1153⟩

def p6_2_2310 : Plan := .split p6_2_4620 p6_2_4621

theorem h6_2_2310 : Box.replay (testDisk 30) 6 2 4 p6_2_2310 b6_2_2310 = true := by
  unfold p6_2_2310
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4620, h6_2_4621⟩

def p6_2_1155 : Plan := .split p6_2_2310 p6_2_2311

theorem h6_2_1155 : Box.replay (testDisk 30) 6 2 4 p6_2_1155 b6_2_1155 = true := by
  unfold p6_2_1155
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2310, h6_2_2311⟩


def p6_2_577 : Plan := .split p6_2_1154 p6_2_1155

theorem h6_2_577 : Box.replay (testDisk 30) 6 2 4 p6_2_577 b6_2_577 = true := by
  unfold p6_2_577
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1154, h6_2_1155⟩


def p6_2_288 : Plan := .split p6_2_576 p6_2_577

theorem h6_2_288 : Box.replay (testDisk 30) 6 2 4 p6_2_288 b6_2_288 = true := by
  unfold p6_2_288
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_576, h6_2_577⟩

def p6_2_289 : Plan := .split p6_2_578 p6_2_579

theorem h6_2_289 : Box.replay (testDisk 30) 6 2 4 p6_2_289 b6_2_289 = true := by
  unfold p6_2_289
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_578, h6_2_579⟩


def p6_2_144 : Plan := .split p6_2_288 p6_2_289

theorem h6_2_144 : Box.replay (testDisk 30) 6 2 4 p6_2_144 b6_2_144 = true := by
  unfold p6_2_144
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_288, h6_2_289⟩

def p6_2_290 : Plan := .split p6_2_580 p6_2_581

theorem h6_2_290 : Box.replay (testDisk 30) 6 2 4 p6_2_290 b6_2_290 = true := by
  unfold p6_2_290
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_580, h6_2_581⟩

def p6_2_145 : Plan := .split p6_2_290 p6_2_291

theorem h6_2_145 : Box.replay (testDisk 30) 6 2 4 p6_2_145 b6_2_145 = true := by
  unfold p6_2_145
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_290, h6_2_291⟩


def p6_2_72 : Plan := .split p6_2_144 p6_2_145

theorem h6_2_72 : Box.replay (testDisk 30) 6 2 4 p6_2_72 b6_2_72 = true := by
  unfold p6_2_72
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_144, h6_2_145⟩

def p6_2_2338 : Plan := .split p6_2_4676 p6_2_4677

theorem h6_2_2338 : Box.replay (testDisk 30) 6 2 4 p6_2_2338 b6_2_2338 = true := by
  unfold p6_2_2338
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4676, h6_2_4677⟩

def p6_2_1169 : Plan := .split p6_2_2338 p6_2_2339

theorem h6_2_1169 : Box.replay (testDisk 30) 6 2 4 p6_2_1169 b6_2_1169 = true := by
  unfold p6_2_1169
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2338, h6_2_2339⟩


def p6_2_584 : Plan := .split p6_2_1168 p6_2_1169

theorem h6_2_584 : Box.replay (testDisk 30) 6 2 4 p6_2_584 b6_2_584 = true := by
  unfold p6_2_584
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1168, h6_2_1169⟩

def p6_2_1171 : Plan := .split p6_2_2342 p6_2_2343

theorem h6_2_1171 : Box.replay (testDisk 30) 6 2 4 p6_2_1171 b6_2_1171 = true := by
  unfold p6_2_1171
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2342, h6_2_2343⟩


def p6_2_585 : Plan := .split p6_2_1170 p6_2_1171

theorem h6_2_585 : Box.replay (testDisk 30) 6 2 4 p6_2_585 b6_2_585 = true := by
  unfold p6_2_585
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1170, h6_2_1171⟩


def p6_2_292 : Plan := .split p6_2_584 p6_2_585

theorem h6_2_292 : Box.replay (testDisk 30) 6 2 4 p6_2_292 b6_2_292 = true := by
  unfold p6_2_292
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_584, h6_2_585⟩

def p6_2_146 : Plan := .split p6_2_292 p6_2_293

theorem h6_2_146 : Box.replay (testDisk 30) 6 2 4 p6_2_146 b6_2_146 = true := by
  unfold p6_2_146
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_292, h6_2_293⟩

def p6_2_294 : Plan := .split p6_2_588 p6_2_589

theorem h6_2_294 : Box.replay (testDisk 30) 6 2 4 p6_2_294 b6_2_294 = true := by
  unfold p6_2_294
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_588, h6_2_589⟩

def p6_2_147 : Plan := .split p6_2_294 p6_2_295

theorem h6_2_147 : Box.replay (testDisk 30) 6 2 4 p6_2_147 b6_2_147 = true := by
  unfold p6_2_147
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_294, h6_2_295⟩


def p6_2_73 : Plan := .split p6_2_146 p6_2_147

theorem h6_2_73 : Box.replay (testDisk 30) 6 2 4 p6_2_73 b6_2_73 = true := by
  unfold p6_2_73
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_146, h6_2_147⟩


def p6_2_36 : Plan := .split p6_2_72 p6_2_73

theorem h6_2_36 : Box.replay (testDisk 30) 6 2 4 p6_2_36 b6_2_36 = true := by
  unfold p6_2_36
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_72, h6_2_73⟩

def p6_2_18 : Plan := .split p6_2_36 p6_2_37

theorem h6_2_18 : Box.replay (testDisk 30) 6 2 4 p6_2_18 b6_2_18 = true := by
  unfold p6_2_18
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_36, h6_2_37⟩

def p6_2_1218 : Plan := .split p6_2_2436 p6_2_2437

theorem h6_2_1218 : Box.replay (testDisk 30) 6 2 4 p6_2_1218 b6_2_1218 = true := by
  unfold p6_2_1218
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2436, h6_2_2437⟩

def p6_2_609 : Plan := .split p6_2_1218 p6_2_1219

theorem h6_2_609 : Box.replay (testDisk 30) 6 2 4 p6_2_609 b6_2_609 = true := by
  unfold p6_2_609
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1218, h6_2_1219⟩


def p6_2_304 : Plan := .split p6_2_608 p6_2_609

theorem h6_2_304 : Box.replay (testDisk 30) 6 2 4 p6_2_304 b6_2_304 = true := by
  unfold p6_2_304
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_608, h6_2_609⟩

def p6_2_152 : Plan := .split p6_2_304 p6_2_305

theorem h6_2_152 : Box.replay (testDisk 30) 6 2 4 p6_2_152 b6_2_152 = true := by
  unfold p6_2_152
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_304, h6_2_305⟩

def p6_2_613 : Plan := .split p6_2_1226 p6_2_1227

theorem h6_2_613 : Box.replay (testDisk 30) 6 2 4 p6_2_613 b6_2_613 = true := by
  unfold p6_2_613
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_1226, h6_2_1227⟩


def p6_2_306 : Plan := .split p6_2_612 p6_2_613

theorem h6_2_306 : Box.replay (testDisk 30) 6 2 4 p6_2_306 b6_2_306 = true := by
  unfold p6_2_306
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_612, h6_2_613⟩

def p6_2_153 : Plan := .split p6_2_306 p6_2_307

theorem h6_2_153 : Box.replay (testDisk 30) 6 2 4 p6_2_153 b6_2_153 = true := by
  unfold p6_2_153
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_306, h6_2_307⟩


def p6_2_76 : Plan := .split p6_2_152 p6_2_153

theorem h6_2_76 : Box.replay (testDisk 30) 6 2 4 p6_2_76 b6_2_76 = true := by
  unfold p6_2_76
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_152, h6_2_153⟩

def p6_2_77 : Plan := .split p6_2_154 p6_2_155

theorem h6_2_77 : Box.replay (testDisk 30) 6 2 4 p6_2_77 b6_2_77 = true := by
  unfold p6_2_77
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_154, h6_2_155⟩


def p6_2_38 : Plan := .split p6_2_76 p6_2_77

theorem h6_2_38 : Box.replay (testDisk 30) 6 2 4 p6_2_38 b6_2_38 = true := by
  unfold p6_2_38
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_76, h6_2_77⟩

def p6_2_19 : Plan := .split p6_2_38 p6_2_39

theorem h6_2_19 : Box.replay (testDisk 30) 6 2 4 p6_2_19 b6_2_19 = true := by
  unfold p6_2_19
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_38, h6_2_39⟩


def p6_2_9 : Plan := .split p6_2_18 p6_2_19

theorem h6_2_9 : Box.replay (testDisk 30) 6 2 4 p6_2_9 b6_2_9 = true := by
  unfold p6_2_9
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_18, h6_2_19⟩


def p6_2_4 : Plan := .split p6_2_8 p6_2_9

theorem h6_2_4 : Box.replay (testDisk 30) 6 2 4 p6_2_4 b6_2_4 = true := by
  unfold p6_2_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_8, h6_2_9⟩

def p6_2_5 : Plan := .split p6_2_10 p6_2_11

theorem h6_2_5 : Box.replay (testDisk 30) 6 2 4 p6_2_5 b6_2_5 = true := by
  unfold p6_2_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_10, h6_2_11⟩


def p6_2_2 : Plan := .split p6_2_4 p6_2_5

theorem h6_2_2 : Box.replay (testDisk 30) 6 2 4 p6_2_2 b6_2_2 = true := by
  unfold p6_2_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_4, h6_2_5⟩

def p6_2_99 : Plan := .split p6_2_198 p6_2_199

theorem h6_2_99 : Box.replay (testDisk 30) 6 2 4 p6_2_99 b6_2_99 = true := by
  unfold p6_2_99
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_198, h6_2_199⟩


def p6_2_49 : Plan := .split p6_2_98 p6_2_99

theorem h6_2_49 : Box.replay (testDisk 30) 6 2 4 p6_2_49 b6_2_49 = true := by
  unfold p6_2_49
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_98, h6_2_99⟩


def p6_2_24 : Plan := .split p6_2_48 p6_2_49

theorem h6_2_24 : Box.replay (testDisk 30) 6 2 4 p6_2_24 b6_2_24 = true := by
  unfold p6_2_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_48, h6_2_49⟩

def p6_2_12 : Plan := .split p6_2_24 p6_2_25

theorem h6_2_12 : Box.replay (testDisk 30) 6 2 4 p6_2_12 b6_2_12 = true := by
  unfold p6_2_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_24, h6_2_25⟩

def p6_2_13 : Plan := .split p6_2_26 p6_2_27

theorem h6_2_13 : Box.replay (testDisk 30) 6 2 4 p6_2_13 b6_2_13 = true := by
  unfold p6_2_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_26, h6_2_27⟩


def p6_2_6 : Plan := .split p6_2_12 p6_2_13

theorem h6_2_6 : Box.replay (testDisk 30) 6 2 4 p6_2_6 b6_2_6 = true := by
  unfold p6_2_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_12, h6_2_13⟩

def p6_2_224 : Plan := .split p6_2_448 p6_2_449

theorem h6_2_224 : Box.replay (testDisk 30) 6 2 4 p6_2_224 b6_2_224 = true := by
  unfold p6_2_224
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_448, h6_2_449⟩

def p6_2_225 : Plan := .split p6_2_450 p6_2_451

theorem h6_2_225 : Box.replay (testDisk 30) 6 2 4 p6_2_225 b6_2_225 = true := by
  unfold p6_2_225
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_450, h6_2_451⟩


def p6_2_112 : Plan := .split p6_2_224 p6_2_225

theorem h6_2_112 : Box.replay (testDisk 30) 6 2 4 p6_2_112 b6_2_112 = true := by
  unfold p6_2_112
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_224, h6_2_225⟩

def p6_2_56 : Plan := .split p6_2_112 p6_2_113

theorem h6_2_56 : Box.replay (testDisk 30) 6 2 4 p6_2_56 b6_2_56 = true := by
  unfold p6_2_56
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_112, h6_2_113⟩

def p6_2_28 : Plan := .split p6_2_56 p6_2_57

theorem h6_2_28 : Box.replay (testDisk 30) 6 2 4 p6_2_28 b6_2_28 = true := by
  unfold p6_2_28
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_56, h6_2_57⟩

def p6_2_232 : Plan := .split p6_2_464 p6_2_465

theorem h6_2_232 : Box.replay (testDisk 30) 6 2 4 p6_2_232 b6_2_232 = true := by
  unfold p6_2_232
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_464, h6_2_465⟩

def p6_2_233 : Plan := .split p6_2_466 p6_2_467

theorem h6_2_233 : Box.replay (testDisk 30) 6 2 4 p6_2_233 b6_2_233 = true := by
  unfold p6_2_233
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_466, h6_2_467⟩


def p6_2_116 : Plan := .split p6_2_232 p6_2_233

theorem h6_2_116 : Box.replay (testDisk 30) 6 2 4 p6_2_116 b6_2_116 = true := by
  unfold p6_2_116
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_232, h6_2_233⟩

def p6_2_58 : Plan := .split p6_2_116 p6_2_117

theorem h6_2_58 : Box.replay (testDisk 30) 6 2 4 p6_2_58 b6_2_58 = true := by
  unfold p6_2_58
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_116, h6_2_117⟩

def p6_2_29 : Plan := .split p6_2_58 p6_2_59

theorem h6_2_29 : Box.replay (testDisk 30) 6 2 4 p6_2_29 b6_2_29 = true := by
  unfold p6_2_29
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_58, h6_2_59⟩


def p6_2_14 : Plan := .split p6_2_28 p6_2_29

theorem h6_2_14 : Box.replay (testDisk 30) 6 2 4 p6_2_14 b6_2_14 = true := by
  unfold p6_2_14
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_28, h6_2_29⟩

def p6_2_7 : Plan := .split p6_2_14 p6_2_15

theorem h6_2_7 : Box.replay (testDisk 30) 6 2 4 p6_2_7 b6_2_7 = true := by
  unfold p6_2_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_14, h6_2_15⟩


def p6_2_3 : Plan := .split p6_2_6 p6_2_7

theorem h6_2_3 : Box.replay (testDisk 30) 6 2 4 p6_2_3 b6_2_3 = true := by
  unfold p6_2_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_6, h6_2_7⟩


def p6_2_1 : Plan := .split p6_2_2 p6_2_3

theorem h6_2_1 : Box.replay (testDisk 30) 6 2 4 p6_2_1 b6_2_1 = true := by
  unfold p6_2_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h6_2_2, h6_2_3⟩


theorem ok6_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 6 2 (6-2) plan = true :=
  ⟨p6_2_1, h6_2_1⟩


end Borcea.DataRank.Replay
