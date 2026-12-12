import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b6_2_1 : Box := Box.initial 6 2

def b6_2_2 : Box := (b6_2_1.contract 6 2).bisect.1

def b6_2_4 : Box := (b6_2_2.contract 6 2).bisect.1

def b6_2_8 : Box := (b6_2_4.contract 6 2).bisect.1

def b6_2_16 : Box := (b6_2_8.contract 6 2).bisect.1

def b6_2_32 : Box := (b6_2_16.contract 6 2).bisect.1

def b6_2_64 : Box := (b6_2_32.contract 6 2).bisect.1


def b6_2_65 : Box := (b6_2_32.contract 6 2).bisect.2

def b6_2_130 : Box := (b6_2_65.contract 6 2).bisect.1

def b6_2_260 : Box := (b6_2_130.contract 6 2).bisect.1

def b6_2_520 : Box := (b6_2_260.contract 6 2).bisect.1


def b6_2_521 : Box := (b6_2_260.contract 6 2).bisect.2

def b6_2_1042 : Box := (b6_2_521.contract 6 2).bisect.1

def b6_2_2084 : Box := (b6_2_1042.contract 6 2).bisect.1

def b6_2_4168 : Box := (b6_2_2084.contract 6 2).bisect.1


def b6_2_4169 : Box := (b6_2_2084.contract 6 2).bisect.2


def b6_2_2085 : Box := (b6_2_1042.contract 6 2).bisect.2


def b6_2_1043 : Box := (b6_2_521.contract 6 2).bisect.2


def b6_2_261 : Box := (b6_2_130.contract 6 2).bisect.2

def b6_2_522 : Box := (b6_2_261.contract 6 2).bisect.1


def b6_2_523 : Box := (b6_2_261.contract 6 2).bisect.2

def b6_2_1046 : Box := (b6_2_523.contract 6 2).bisect.1


def b6_2_1047 : Box := (b6_2_523.contract 6 2).bisect.2


def b6_2_131 : Box := (b6_2_65.contract 6 2).bisect.2


def b6_2_33 : Box := (b6_2_16.contract 6 2).bisect.2

def b6_2_66 : Box := (b6_2_33.contract 6 2).bisect.1


def b6_2_67 : Box := (b6_2_33.contract 6 2).bisect.2

def b6_2_134 : Box := (b6_2_67.contract 6 2).bisect.1

def b6_2_268 : Box := (b6_2_134.contract 6 2).bisect.1


def b6_2_269 : Box := (b6_2_134.contract 6 2).bisect.2


def b6_2_135 : Box := (b6_2_67.contract 6 2).bisect.2


def b6_2_17 : Box := (b6_2_8.contract 6 2).bisect.2


def b6_2_9 : Box := (b6_2_4.contract 6 2).bisect.2

def b6_2_18 : Box := (b6_2_9.contract 6 2).bisect.1

def b6_2_36 : Box := (b6_2_18.contract 6 2).bisect.1

def b6_2_72 : Box := (b6_2_36.contract 6 2).bisect.1

def b6_2_144 : Box := (b6_2_72.contract 6 2).bisect.1

def b6_2_288 : Box := (b6_2_144.contract 6 2).bisect.1

def b6_2_576 : Box := (b6_2_288.contract 6 2).bisect.1

def b6_2_1152 : Box := (b6_2_576.contract 6 2).bisect.1

def b6_2_2304 : Box := (b6_2_1152.contract 6 2).bisect.1

def b6_2_4608 : Box := (b6_2_2304.contract 6 2).bisect.1

def b6_2_9216 : Box := (b6_2_4608.contract 6 2).bisect.1

def b6_2_18432 : Box := (b6_2_9216.contract 6 2).bisect.1


def b6_2_18433 : Box := (b6_2_9216.contract 6 2).bisect.2


def b6_2_9217 : Box := (b6_2_4608.contract 6 2).bisect.2

def b6_2_18434 : Box := (b6_2_9217.contract 6 2).bisect.1

def b6_2_36868 : Box := (b6_2_18434.contract 6 2).bisect.1

def b6_2_73736 : Box := (b6_2_36868.contract 6 2).bisect.1

def b6_2_147472 : Box := (b6_2_73736.contract 6 2).bisect.1


def b6_2_147473 : Box := (b6_2_73736.contract 6 2).bisect.2


def b6_2_73737 : Box := (b6_2_36868.contract 6 2).bisect.2


def b6_2_36869 : Box := (b6_2_18434.contract 6 2).bisect.2


def b6_2_18435 : Box := (b6_2_9217.contract 6 2).bisect.2


def b6_2_4609 : Box := (b6_2_2304.contract 6 2).bisect.2


def b6_2_2305 : Box := (b6_2_1152.contract 6 2).bisect.2

def b6_2_4610 : Box := (b6_2_2305.contract 6 2).bisect.1


def b6_2_4611 : Box := (b6_2_2305.contract 6 2).bisect.2


def b6_2_1153 : Box := (b6_2_576.contract 6 2).bisect.2

def b6_2_2306 : Box := (b6_2_1153.contract 6 2).bisect.1

def b6_2_4612 : Box := (b6_2_2306.contract 6 2).bisect.1

def b6_2_9224 : Box := (b6_2_4612.contract 6 2).bisect.1


def b6_2_9225 : Box := (b6_2_4612.contract 6 2).bisect.2


def b6_2_4613 : Box := (b6_2_2306.contract 6 2).bisect.2


def b6_2_2307 : Box := (b6_2_1153.contract 6 2).bisect.2


def b6_2_577 : Box := (b6_2_288.contract 6 2).bisect.2

def b6_2_1154 : Box := (b6_2_577.contract 6 2).bisect.1


def b6_2_1155 : Box := (b6_2_577.contract 6 2).bisect.2

def b6_2_2310 : Box := (b6_2_1155.contract 6 2).bisect.1

def b6_2_4620 : Box := (b6_2_2310.contract 6 2).bisect.1


def b6_2_4621 : Box := (b6_2_2310.contract 6 2).bisect.2


def b6_2_2311 : Box := (b6_2_1155.contract 6 2).bisect.2


def b6_2_289 : Box := (b6_2_144.contract 6 2).bisect.2

def b6_2_578 : Box := (b6_2_289.contract 6 2).bisect.1


def b6_2_579 : Box := (b6_2_289.contract 6 2).bisect.2


def b6_2_145 : Box := (b6_2_72.contract 6 2).bisect.2

def b6_2_290 : Box := (b6_2_145.contract 6 2).bisect.1

def b6_2_580 : Box := (b6_2_290.contract 6 2).bisect.1


def b6_2_581 : Box := (b6_2_290.contract 6 2).bisect.2


def b6_2_291 : Box := (b6_2_145.contract 6 2).bisect.2


def b6_2_73 : Box := (b6_2_36.contract 6 2).bisect.2

def b6_2_146 : Box := (b6_2_73.contract 6 2).bisect.1

def b6_2_292 : Box := (b6_2_146.contract 6 2).bisect.1

def b6_2_584 : Box := (b6_2_292.contract 6 2).bisect.1

def b6_2_1168 : Box := (b6_2_584.contract 6 2).bisect.1


def b6_2_1169 : Box := (b6_2_584.contract 6 2).bisect.2

def b6_2_2338 : Box := (b6_2_1169.contract 6 2).bisect.1

def b6_2_4676 : Box := (b6_2_2338.contract 6 2).bisect.1


def b6_2_4677 : Box := (b6_2_2338.contract 6 2).bisect.2


def b6_2_2339 : Box := (b6_2_1169.contract 6 2).bisect.2


def b6_2_585 : Box := (b6_2_292.contract 6 2).bisect.2

def b6_2_1170 : Box := (b6_2_585.contract 6 2).bisect.1


def b6_2_1171 : Box := (b6_2_585.contract 6 2).bisect.2

def b6_2_2342 : Box := (b6_2_1171.contract 6 2).bisect.1


def b6_2_2343 : Box := (b6_2_1171.contract 6 2).bisect.2


def b6_2_293 : Box := (b6_2_146.contract 6 2).bisect.2


def b6_2_147 : Box := (b6_2_73.contract 6 2).bisect.2

def b6_2_294 : Box := (b6_2_147.contract 6 2).bisect.1

def b6_2_588 : Box := (b6_2_294.contract 6 2).bisect.1


def b6_2_589 : Box := (b6_2_294.contract 6 2).bisect.2


def b6_2_295 : Box := (b6_2_147.contract 6 2).bisect.2


def b6_2_37 : Box := (b6_2_18.contract 6 2).bisect.2


def b6_2_19 : Box := (b6_2_9.contract 6 2).bisect.2

def b6_2_38 : Box := (b6_2_19.contract 6 2).bisect.1

def b6_2_76 : Box := (b6_2_38.contract 6 2).bisect.1

def b6_2_152 : Box := (b6_2_76.contract 6 2).bisect.1

def b6_2_304 : Box := (b6_2_152.contract 6 2).bisect.1

def b6_2_608 : Box := (b6_2_304.contract 6 2).bisect.1


def b6_2_609 : Box := (b6_2_304.contract 6 2).bisect.2

def b6_2_1218 : Box := (b6_2_609.contract 6 2).bisect.1

def b6_2_2436 : Box := (b6_2_1218.contract 6 2).bisect.1


def b6_2_2437 : Box := (b6_2_1218.contract 6 2).bisect.2


def b6_2_1219 : Box := (b6_2_609.contract 6 2).bisect.2


def b6_2_305 : Box := (b6_2_152.contract 6 2).bisect.2


def b6_2_153 : Box := (b6_2_76.contract 6 2).bisect.2

def b6_2_306 : Box := (b6_2_153.contract 6 2).bisect.1

def b6_2_612 : Box := (b6_2_306.contract 6 2).bisect.1


def b6_2_613 : Box := (b6_2_306.contract 6 2).bisect.2

def b6_2_1226 : Box := (b6_2_613.contract 6 2).bisect.1


def b6_2_1227 : Box := (b6_2_613.contract 6 2).bisect.2


def b6_2_307 : Box := (b6_2_153.contract 6 2).bisect.2


def b6_2_77 : Box := (b6_2_38.contract 6 2).bisect.2

def b6_2_154 : Box := (b6_2_77.contract 6 2).bisect.1


def b6_2_155 : Box := (b6_2_77.contract 6 2).bisect.2


def b6_2_39 : Box := (b6_2_19.contract 6 2).bisect.2


def b6_2_5 : Box := (b6_2_2.contract 6 2).bisect.2

def b6_2_10 : Box := (b6_2_5.contract 6 2).bisect.1


def b6_2_11 : Box := (b6_2_5.contract 6 2).bisect.2


def b6_2_3 : Box := (b6_2_1.contract 6 2).bisect.2

def b6_2_6 : Box := (b6_2_3.contract 6 2).bisect.1

def b6_2_12 : Box := (b6_2_6.contract 6 2).bisect.1

def b6_2_24 : Box := (b6_2_12.contract 6 2).bisect.1

def b6_2_48 : Box := (b6_2_24.contract 6 2).bisect.1


def b6_2_49 : Box := (b6_2_24.contract 6 2).bisect.2

def b6_2_98 : Box := (b6_2_49.contract 6 2).bisect.1


def b6_2_99 : Box := (b6_2_49.contract 6 2).bisect.2

def b6_2_198 : Box := (b6_2_99.contract 6 2).bisect.1


def b6_2_199 : Box := (b6_2_99.contract 6 2).bisect.2


def b6_2_25 : Box := (b6_2_12.contract 6 2).bisect.2


def b6_2_13 : Box := (b6_2_6.contract 6 2).bisect.2

def b6_2_26 : Box := (b6_2_13.contract 6 2).bisect.1


def b6_2_27 : Box := (b6_2_13.contract 6 2).bisect.2


def b6_2_7 : Box := (b6_2_3.contract 6 2).bisect.2

def b6_2_14 : Box := (b6_2_7.contract 6 2).bisect.1

def b6_2_28 : Box := (b6_2_14.contract 6 2).bisect.1

def b6_2_56 : Box := (b6_2_28.contract 6 2).bisect.1

def b6_2_112 : Box := (b6_2_56.contract 6 2).bisect.1

def b6_2_224 : Box := (b6_2_112.contract 6 2).bisect.1

def b6_2_448 : Box := (b6_2_224.contract 6 2).bisect.1


def b6_2_449 : Box := (b6_2_224.contract 6 2).bisect.2


def b6_2_225 : Box := (b6_2_112.contract 6 2).bisect.2

def b6_2_450 : Box := (b6_2_225.contract 6 2).bisect.1


def b6_2_451 : Box := (b6_2_225.contract 6 2).bisect.2


def b6_2_113 : Box := (b6_2_56.contract 6 2).bisect.2


def b6_2_57 : Box := (b6_2_28.contract 6 2).bisect.2


def b6_2_29 : Box := (b6_2_14.contract 6 2).bisect.2

def b6_2_58 : Box := (b6_2_29.contract 6 2).bisect.1

def b6_2_116 : Box := (b6_2_58.contract 6 2).bisect.1

def b6_2_232 : Box := (b6_2_116.contract 6 2).bisect.1

def b6_2_464 : Box := (b6_2_232.contract 6 2).bisect.1


def b6_2_465 : Box := (b6_2_232.contract 6 2).bisect.2


def b6_2_233 : Box := (b6_2_116.contract 6 2).bisect.2

def b6_2_466 : Box := (b6_2_233.contract 6 2).bisect.1


def b6_2_467 : Box := (b6_2_233.contract 6 2).bisect.2


def b6_2_117 : Box := (b6_2_58.contract 6 2).bisect.2


def b6_2_59 : Box := (b6_2_29.contract 6 2).bisect.2


def b6_2_15 : Box := (b6_2_7.contract 6 2).bisect.2



end Borcea.DataRank.Replay
