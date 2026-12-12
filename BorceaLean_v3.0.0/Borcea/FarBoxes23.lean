import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b23_2_1 : Box := Box.initial 23 2


def b23_3_1 : Box := Box.initial 23 3


def b23_4_1 : Box := Box.initial 23 4

def b23_4_2 : Box := (b23_4_1.contract 23 4).bisect.1


def b23_4_3 : Box := (b23_4_1.contract 23 4).bisect.2


def b23_5_1 : Box := Box.initial 23 5

def b23_5_2 : Box := (b23_5_1.contract 23 5).bisect.1

def b23_5_4 : Box := (b23_5_2.contract 23 5).bisect.1

def b23_5_8 : Box := (b23_5_4.contract 23 5).bisect.1


def b23_5_9 : Box := (b23_5_4.contract 23 5).bisect.2

def b23_5_18 : Box := (b23_5_9.contract 23 5).bisect.1

def b23_5_36 : Box := (b23_5_18.contract 23 5).bisect.1

def b23_5_72 : Box := (b23_5_36.contract 23 5).bisect.1


def b23_5_73 : Box := (b23_5_36.contract 23 5).bisect.2

def b23_5_146 : Box := (b23_5_73.contract 23 5).bisect.1


def b23_5_147 : Box := (b23_5_73.contract 23 5).bisect.2


def b23_5_37 : Box := (b23_5_18.contract 23 5).bisect.2


def b23_5_19 : Box := (b23_5_9.contract 23 5).bisect.2


def b23_5_5 : Box := (b23_5_2.contract 23 5).bisect.2


def b23_5_3 : Box := (b23_5_1.contract 23 5).bisect.2

def b23_5_6 : Box := (b23_5_3.contract 23 5).bisect.1

def b23_5_12 : Box := (b23_5_6.contract 23 5).bisect.1

def b23_5_24 : Box := (b23_5_12.contract 23 5).bisect.1

def b23_5_48 : Box := (b23_5_24.contract 23 5).bisect.1

def b23_5_96 : Box := (b23_5_48.contract 23 5).bisect.1

def b23_5_192 : Box := (b23_5_96.contract 23 5).bisect.1


def b23_5_193 : Box := (b23_5_96.contract 23 5).bisect.2


def b23_5_97 : Box := (b23_5_48.contract 23 5).bisect.2


def b23_5_49 : Box := (b23_5_24.contract 23 5).bisect.2


def b23_5_25 : Box := (b23_5_12.contract 23 5).bisect.2

def b23_5_50 : Box := (b23_5_25.contract 23 5).bisect.1

def b23_5_100 : Box := (b23_5_50.contract 23 5).bisect.1


def b23_5_101 : Box := (b23_5_50.contract 23 5).bisect.2


def b23_5_51 : Box := (b23_5_25.contract 23 5).bisect.2


def b23_5_13 : Box := (b23_5_6.contract 23 5).bisect.2


def b23_5_7 : Box := (b23_5_3.contract 23 5).bisect.2


def b23_6_1 : Box := Box.initial 23 6

def b23_6_2 : Box := (b23_6_1.contract 23 6).bisect.1


def b23_6_3 : Box := (b23_6_1.contract 23 6).bisect.2

def b23_6_6 : Box := (b23_6_3.contract 23 6).bisect.1


def b23_6_7 : Box := (b23_6_3.contract 23 6).bisect.2

def b23_6_14 : Box := (b23_6_7.contract 23 6).bisect.1


def b23_6_15 : Box := (b23_6_7.contract 23 6).bisect.2

def b23_6_30 : Box := (b23_6_15.contract 23 6).bisect.1


def b23_6_31 : Box := (b23_6_15.contract 23 6).bisect.2


def b23_7_1 : Box := Box.initial 23 7



end Borcea.DataRank.Replay
