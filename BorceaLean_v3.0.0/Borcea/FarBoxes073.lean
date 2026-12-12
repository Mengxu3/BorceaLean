import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b7_3_1 : Box := Box.initial 7 3

def b7_3_2 : Box := (b7_3_1.contract 7 3).bisect.1

def b7_3_4 : Box := (b7_3_2.contract 7 3).bisect.1


def b7_3_5 : Box := (b7_3_2.contract 7 3).bisect.2


def b7_3_3 : Box := (b7_3_1.contract 7 3).bisect.2

def b7_3_6 : Box := (b7_3_3.contract 7 3).bisect.1

def b7_3_12 : Box := (b7_3_6.contract 7 3).bisect.1

def b7_3_24 : Box := (b7_3_12.contract 7 3).bisect.1

def b7_3_48 : Box := (b7_3_24.contract 7 3).bisect.1


def b7_3_49 : Box := (b7_3_24.contract 7 3).bisect.2


def b7_3_25 : Box := (b7_3_12.contract 7 3).bisect.2


def b7_3_13 : Box := (b7_3_6.contract 7 3).bisect.2

def b7_3_26 : Box := (b7_3_13.contract 7 3).bisect.1

def b7_3_52 : Box := (b7_3_26.contract 7 3).bisect.1

def b7_3_104 : Box := (b7_3_52.contract 7 3).bisect.1

def b7_3_208 : Box := (b7_3_104.contract 7 3).bisect.1


def b7_3_209 : Box := (b7_3_104.contract 7 3).bisect.2

def b7_3_418 : Box := (b7_3_209.contract 7 3).bisect.1


def b7_3_419 : Box := (b7_3_209.contract 7 3).bisect.2


def b7_3_105 : Box := (b7_3_52.contract 7 3).bisect.2

def b7_3_210 : Box := (b7_3_105.contract 7 3).bisect.1


def b7_3_211 : Box := (b7_3_105.contract 7 3).bisect.2

def b7_3_422 : Box := (b7_3_211.contract 7 3).bisect.1

def b7_3_844 : Box := (b7_3_422.contract 7 3).bisect.1


def b7_3_845 : Box := (b7_3_422.contract 7 3).bisect.2


def b7_3_423 : Box := (b7_3_211.contract 7 3).bisect.2

def b7_3_846 : Box := (b7_3_423.contract 7 3).bisect.1


def b7_3_847 : Box := (b7_3_423.contract 7 3).bisect.2


def b7_3_53 : Box := (b7_3_26.contract 7 3).bisect.2

def b7_3_106 : Box := (b7_3_53.contract 7 3).bisect.1


def b7_3_107 : Box := (b7_3_53.contract 7 3).bisect.2

def b7_3_214 : Box := (b7_3_107.contract 7 3).bisect.1


def b7_3_215 : Box := (b7_3_107.contract 7 3).bisect.2


def b7_3_27 : Box := (b7_3_13.contract 7 3).bisect.2

def b7_3_54 : Box := (b7_3_27.contract 7 3).bisect.1

def b7_3_108 : Box := (b7_3_54.contract 7 3).bisect.1


def b7_3_109 : Box := (b7_3_54.contract 7 3).bisect.2

def b7_3_218 : Box := (b7_3_109.contract 7 3).bisect.1

def b7_3_436 : Box := (b7_3_218.contract 7 3).bisect.1

def b7_3_872 : Box := (b7_3_436.contract 7 3).bisect.1


def b7_3_873 : Box := (b7_3_436.contract 7 3).bisect.2

def b7_3_1746 : Box := (b7_3_873.contract 7 3).bisect.1

def b7_3_3492 : Box := (b7_3_1746.contract 7 3).bisect.1

def b7_3_6984 : Box := (b7_3_3492.contract 7 3).bisect.1


def b7_3_6985 : Box := (b7_3_3492.contract 7 3).bisect.2


def b7_3_3493 : Box := (b7_3_1746.contract 7 3).bisect.2


def b7_3_1747 : Box := (b7_3_873.contract 7 3).bisect.2


def b7_3_437 : Box := (b7_3_218.contract 7 3).bisect.2


def b7_3_219 : Box := (b7_3_109.contract 7 3).bisect.2


def b7_3_55 : Box := (b7_3_27.contract 7 3).bisect.2


def b7_3_7 : Box := (b7_3_3.contract 7 3).bisect.2



end Borcea.DataRank.Replay
