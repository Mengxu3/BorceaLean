import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b7_2_1 : Box := Box.initial 7 2

def b7_2_2 : Box := (b7_2_1.contract 7 2).bisect.1

def b7_2_4 : Box := (b7_2_2.contract 7 2).bisect.1

def b7_2_8 : Box := (b7_2_4.contract 7 2).bisect.1

def b7_2_16 : Box := (b7_2_8.contract 7 2).bisect.1


def b7_2_17 : Box := (b7_2_8.contract 7 2).bisect.2

def b7_2_34 : Box := (b7_2_17.contract 7 2).bisect.1

def b7_2_68 : Box := (b7_2_34.contract 7 2).bisect.1

def b7_2_136 : Box := (b7_2_68.contract 7 2).bisect.1


def b7_2_137 : Box := (b7_2_68.contract 7 2).bisect.2

def b7_2_274 : Box := (b7_2_137.contract 7 2).bisect.1

def b7_2_548 : Box := (b7_2_274.contract 7 2).bisect.1

def b7_2_1096 : Box := (b7_2_548.contract 7 2).bisect.1

def b7_2_2192 : Box := (b7_2_1096.contract 7 2).bisect.1


def b7_2_2193 : Box := (b7_2_1096.contract 7 2).bisect.2


def b7_2_1097 : Box := (b7_2_548.contract 7 2).bisect.2

def b7_2_2194 : Box := (b7_2_1097.contract 7 2).bisect.1

def b7_2_4388 : Box := (b7_2_2194.contract 7 2).bisect.1

def b7_2_8776 : Box := (b7_2_4388.contract 7 2).bisect.1


def b7_2_8777 : Box := (b7_2_4388.contract 7 2).bisect.2


def b7_2_4389 : Box := (b7_2_2194.contract 7 2).bisect.2


def b7_2_2195 : Box := (b7_2_1097.contract 7 2).bisect.2


def b7_2_549 : Box := (b7_2_274.contract 7 2).bisect.2

def b7_2_1098 : Box := (b7_2_549.contract 7 2).bisect.1


def b7_2_1099 : Box := (b7_2_549.contract 7 2).bisect.2


def b7_2_275 : Box := (b7_2_137.contract 7 2).bisect.2


def b7_2_69 : Box := (b7_2_34.contract 7 2).bisect.2


def b7_2_35 : Box := (b7_2_17.contract 7 2).bisect.2


def b7_2_9 : Box := (b7_2_4.contract 7 2).bisect.2


def b7_2_5 : Box := (b7_2_2.contract 7 2).bisect.2


def b7_2_3 : Box := (b7_2_1.contract 7 2).bisect.2

def b7_2_6 : Box := (b7_2_3.contract 7 2).bisect.1

def b7_2_12 : Box := (b7_2_6.contract 7 2).bisect.1

def b7_2_24 : Box := (b7_2_12.contract 7 2).bisect.1

def b7_2_48 : Box := (b7_2_24.contract 7 2).bisect.1

def b7_2_96 : Box := (b7_2_48.contract 7 2).bisect.1

def b7_2_192 : Box := (b7_2_96.contract 7 2).bisect.1

def b7_2_384 : Box := (b7_2_192.contract 7 2).bisect.1

def b7_2_768 : Box := (b7_2_384.contract 7 2).bisect.1

def b7_2_1536 : Box := (b7_2_768.contract 7 2).bisect.1

def b7_2_3072 : Box := (b7_2_1536.contract 7 2).bisect.1

def b7_2_6144 : Box := (b7_2_3072.contract 7 2).bisect.1

def b7_2_12288 : Box := (b7_2_6144.contract 7 2).bisect.1

def b7_2_24576 : Box := (b7_2_12288.contract 7 2).bisect.1


def b7_2_24577 : Box := (b7_2_12288.contract 7 2).bisect.2

def b7_2_49154 : Box := (b7_2_24577.contract 7 2).bisect.1


def b7_2_49155 : Box := (b7_2_24577.contract 7 2).bisect.2


def b7_2_12289 : Box := (b7_2_6144.contract 7 2).bisect.2


def b7_2_6145 : Box := (b7_2_3072.contract 7 2).bisect.2


def b7_2_3073 : Box := (b7_2_1536.contract 7 2).bisect.2

def b7_2_6146 : Box := (b7_2_3073.contract 7 2).bisect.1

def b7_2_12292 : Box := (b7_2_6146.contract 7 2).bisect.1

def b7_2_24584 : Box := (b7_2_12292.contract 7 2).bisect.1

def b7_2_49168 : Box := (b7_2_24584.contract 7 2).bisect.1


def b7_2_49169 : Box := (b7_2_24584.contract 7 2).bisect.2


def b7_2_24585 : Box := (b7_2_12292.contract 7 2).bisect.2


def b7_2_12293 : Box := (b7_2_6146.contract 7 2).bisect.2


def b7_2_6147 : Box := (b7_2_3073.contract 7 2).bisect.2


def b7_2_1537 : Box := (b7_2_768.contract 7 2).bisect.2


def b7_2_769 : Box := (b7_2_384.contract 7 2).bisect.2

def b7_2_1538 : Box := (b7_2_769.contract 7 2).bisect.1


def b7_2_1539 : Box := (b7_2_769.contract 7 2).bisect.2


def b7_2_385 : Box := (b7_2_192.contract 7 2).bisect.2

def b7_2_770 : Box := (b7_2_385.contract 7 2).bisect.1

def b7_2_1540 : Box := (b7_2_770.contract 7 2).bisect.1

def b7_2_3080 : Box := (b7_2_1540.contract 7 2).bisect.1

def b7_2_6160 : Box := (b7_2_3080.contract 7 2).bisect.1


def b7_2_6161 : Box := (b7_2_3080.contract 7 2).bisect.2


def b7_2_3081 : Box := (b7_2_1540.contract 7 2).bisect.2


def b7_2_1541 : Box := (b7_2_770.contract 7 2).bisect.2


def b7_2_771 : Box := (b7_2_385.contract 7 2).bisect.2


def b7_2_193 : Box := (b7_2_96.contract 7 2).bisect.2

def b7_2_386 : Box := (b7_2_193.contract 7 2).bisect.1


def b7_2_387 : Box := (b7_2_193.contract 7 2).bisect.2

def b7_2_774 : Box := (b7_2_387.contract 7 2).bisect.1


def b7_2_775 : Box := (b7_2_387.contract 7 2).bisect.2


def b7_2_97 : Box := (b7_2_48.contract 7 2).bisect.2

def b7_2_194 : Box := (b7_2_97.contract 7 2).bisect.1


def b7_2_195 : Box := (b7_2_97.contract 7 2).bisect.2


def b7_2_49 : Box := (b7_2_24.contract 7 2).bisect.2

def b7_2_98 : Box := (b7_2_49.contract 7 2).bisect.1

def b7_2_196 : Box := (b7_2_98.contract 7 2).bisect.1

def b7_2_392 : Box := (b7_2_196.contract 7 2).bisect.1

def b7_2_784 : Box := (b7_2_392.contract 7 2).bisect.1


def b7_2_785 : Box := (b7_2_392.contract 7 2).bisect.2


def b7_2_393 : Box := (b7_2_196.contract 7 2).bisect.2


def b7_2_197 : Box := (b7_2_98.contract 7 2).bisect.2


def b7_2_99 : Box := (b7_2_49.contract 7 2).bisect.2

def b7_2_198 : Box := (b7_2_99.contract 7 2).bisect.1

def b7_2_396 : Box := (b7_2_198.contract 7 2).bisect.1


def b7_2_397 : Box := (b7_2_198.contract 7 2).bisect.2


def b7_2_199 : Box := (b7_2_99.contract 7 2).bisect.2


def b7_2_25 : Box := (b7_2_12.contract 7 2).bisect.2

def b7_2_50 : Box := (b7_2_25.contract 7 2).bisect.1

def b7_2_100 : Box := (b7_2_50.contract 7 2).bisect.1

def b7_2_200 : Box := (b7_2_100.contract 7 2).bisect.1


def b7_2_201 : Box := (b7_2_100.contract 7 2).bisect.2


def b7_2_101 : Box := (b7_2_50.contract 7 2).bisect.2


def b7_2_51 : Box := (b7_2_25.contract 7 2).bisect.2


def b7_2_13 : Box := (b7_2_6.contract 7 2).bisect.2


def b7_2_7 : Box := (b7_2_3.contract 7 2).bisect.2

def b7_2_14 : Box := (b7_2_7.contract 7 2).bisect.1

def b7_2_28 : Box := (b7_2_14.contract 7 2).bisect.1

def b7_2_56 : Box := (b7_2_28.contract 7 2).bisect.1

def b7_2_112 : Box := (b7_2_56.contract 7 2).bisect.1


def b7_2_113 : Box := (b7_2_56.contract 7 2).bisect.2


def b7_2_57 : Box := (b7_2_28.contract 7 2).bisect.2


def b7_2_29 : Box := (b7_2_14.contract 7 2).bisect.2


def b7_2_15 : Box := (b7_2_7.contract 7 2).bisect.2



end Borcea.DataRank.Replay
