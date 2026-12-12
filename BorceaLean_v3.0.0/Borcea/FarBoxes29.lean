import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b29_2_1 : Box := Box.initial 29 2


def b29_3_1 : Box := Box.initial 29 3


def b29_4_1 : Box := Box.initial 29 4


def b29_5_1 : Box := Box.initial 29 5


def b29_6_1 : Box := Box.initial 29 6

def b29_6_2 : Box := (b29_6_1.contract 29 6).bisect.1

def b29_6_4 : Box := (b29_6_2.contract 29 6).bisect.1


def b29_6_5 : Box := (b29_6_2.contract 29 6).bisect.2


def b29_6_3 : Box := (b29_6_1.contract 29 6).bisect.2

def b29_6_6 : Box := (b29_6_3.contract 29 6).bisect.1

def b29_6_12 : Box := (b29_6_6.contract 29 6).bisect.1


def b29_6_13 : Box := (b29_6_6.contract 29 6).bisect.2


def b29_6_7 : Box := (b29_6_3.contract 29 6).bisect.2


def b29_7_1 : Box := Box.initial 29 7

def b29_7_2 : Box := (b29_7_1.contract 29 7).bisect.1


def b29_7_3 : Box := (b29_7_1.contract 29 7).bisect.2

def b29_7_6 : Box := (b29_7_3.contract 29 7).bisect.1

def b29_7_12 : Box := (b29_7_6.contract 29 7).bisect.1


def b29_7_13 : Box := (b29_7_6.contract 29 7).bisect.2


def b29_7_7 : Box := (b29_7_3.contract 29 7).bisect.2

def b29_7_14 : Box := (b29_7_7.contract 29 7).bisect.1

def b29_7_28 : Box := (b29_7_14.contract 29 7).bisect.1


def b29_7_29 : Box := (b29_7_14.contract 29 7).bisect.2

def b29_7_58 : Box := (b29_7_29.contract 29 7).bisect.1

def b29_7_116 : Box := (b29_7_58.contract 29 7).bisect.1

def b29_7_232 : Box := (b29_7_116.contract 29 7).bisect.1


def b29_7_233 : Box := (b29_7_116.contract 29 7).bisect.2


def b29_7_117 : Box := (b29_7_58.contract 29 7).bisect.2


def b29_7_59 : Box := (b29_7_29.contract 29 7).bisect.2

def b29_7_118 : Box := (b29_7_59.contract 29 7).bisect.1


def b29_7_119 : Box := (b29_7_59.contract 29 7).bisect.2


def b29_7_15 : Box := (b29_7_7.contract 29 7).bisect.2



end Borcea.DataRank.Replay
