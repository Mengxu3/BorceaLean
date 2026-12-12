import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b22_2_1 : Box := Box.initial 22 2


def b22_3_1 : Box := Box.initial 22 3


def b22_4_1 : Box := Box.initial 22 4

def b22_4_2 : Box := (b22_4_1.contract 22 4).bisect.1


def b22_4_3 : Box := (b22_4_1.contract 22 4).bisect.2


def b22_5_1 : Box := Box.initial 22 5

def b22_5_2 : Box := (b22_5_1.contract 22 5).bisect.1

def b22_5_4 : Box := (b22_5_2.contract 22 5).bisect.1

def b22_5_8 : Box := (b22_5_4.contract 22 5).bisect.1


def b22_5_9 : Box := (b22_5_4.contract 22 5).bisect.2

def b22_5_18 : Box := (b22_5_9.contract 22 5).bisect.1


def b22_5_19 : Box := (b22_5_9.contract 22 5).bisect.2


def b22_5_5 : Box := (b22_5_2.contract 22 5).bisect.2


def b22_5_3 : Box := (b22_5_1.contract 22 5).bisect.2

def b22_5_6 : Box := (b22_5_3.contract 22 5).bisect.1

def b22_5_12 : Box := (b22_5_6.contract 22 5).bisect.1

def b22_5_24 : Box := (b22_5_12.contract 22 5).bisect.1

def b22_5_48 : Box := (b22_5_24.contract 22 5).bisect.1

def b22_5_96 : Box := (b22_5_48.contract 22 5).bisect.1

def b22_5_192 : Box := (b22_5_96.contract 22 5).bisect.1


def b22_5_193 : Box := (b22_5_96.contract 22 5).bisect.2


def b22_5_97 : Box := (b22_5_48.contract 22 5).bisect.2


def b22_5_49 : Box := (b22_5_24.contract 22 5).bisect.2


def b22_5_25 : Box := (b22_5_12.contract 22 5).bisect.2

def b22_5_50 : Box := (b22_5_25.contract 22 5).bisect.1


def b22_5_51 : Box := (b22_5_25.contract 22 5).bisect.2


def b22_5_13 : Box := (b22_5_6.contract 22 5).bisect.2

def b22_5_26 : Box := (b22_5_13.contract 22 5).bisect.1


def b22_5_27 : Box := (b22_5_13.contract 22 5).bisect.2


def b22_5_7 : Box := (b22_5_3.contract 22 5).bisect.2


def b22_6_1 : Box := Box.initial 22 6

def b22_6_2 : Box := (b22_6_1.contract 22 6).bisect.1


def b22_6_3 : Box := (b22_6_1.contract 22 6).bisect.2



end Borcea.DataRank.Replay
