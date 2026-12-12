import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b26_2_1 : Box := Box.initial 26 2


def p26_2_1 : Plan := (.split (.split (.leaf (.leaf 567934400)) (.leaf (.leaf 475954040))) (.split (.leaf (.leaf 317378993)) (.leaf (.leaf 388023424))))

theorem h26_2_1 : Box.replay (testDisk 30) 26 2 24 p26_2_1 b26_2_1 = true := by decide +kernel


theorem ok26_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 26 2 (26-2) plan = true :=
  ⟨p26_2_1, h26_2_1⟩
def b26_3_1 : Box := Box.initial 26 3


def p26_3_1 : Plan := (.split (.split (.leaf (.leaf 433744346)) (.leaf (.split (.split (.split (.split (.leaf 366237396) (.leaf 424917152)) (.leaf 473442020)) (.leaf 527963870)) (.split (.leaf 588545766) (.leaf 636946344))))) (.split (.split (.leaf (.leaf 338461270)) (.leaf (.leaf 505003468))) (.leaf (.leaf 408369564))))

theorem h26_3_1 : Box.replay (testDisk 30) 26 3 23 p26_3_1 b26_3_1 = true := by decide +kernel


theorem ok26_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 26 3 (26-3) plan = true :=
  ⟨p26_3_1, h26_3_1⟩
def b26_4_1 : Box := Box.initial 26 4


def p26_4_1 : Plan := (.split (.split (.split (.leaf (.leaf 466902675)) (.split (.leaf (.leaf 510485269)) (.leaf (.split (.split (.leaf 281653600) (.leaf 443687391)) (.leaf 517893990))))) (.split (.split (.leaf (.leaf 270740284)) (.leaf (.leaf 333693762))) (.leaf (.leaf 352671928)))) (.split (.split (.leaf (.split (.leaf 421267425) (.leaf 578540741))) (.leaf (.leaf 421850616))) (.leaf (.leaf 515446742))))

theorem h26_4_1 : Box.replay (testDisk 30) 26 4 22 p26_4_1 b26_4_1 = true := by decide +kernel


theorem ok26_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 26 4 (26-4) plan = true :=
  ⟨p26_4_1, h26_4_1⟩
def b26_5_1 : Box := Box.initial 26 5

def b26_5_2 : Box := (b26_5_1.contract 26 5).bisect.1


def p26_5_2 : Plan := (.split (.split (.leaf (.leaf 373483556)) (.split (.split (.split (.leaf (.leaf 501689194)) (.leaf (.split (.split (.leaf 316573008) (.leaf 490782096)) (.leaf 519131860)))) (.leaf (.leaf 513697652))) (.split (.split (.leaf (.leaf 448275700)) (.leaf (.leaf 410418000))) (.leaf (.leaf 446203710))))) (.split (.split (.leaf (.leaf 257311218)) (.leaf (.leaf 244778538))) (.leaf (.leaf 354784809))))

theorem h26_5_2 : Box.replay (testDisk 30) 26 5 21 p26_5_2 b26_5_2 = true := by decide +kernel

def b26_5_3 : Box := (b26_5_1.contract 26 5).bisect.2


def p26_5_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 313363924) (.leaf 500875704)) (.leaf 536399570))) (.leaf (.split (.leaf 352720512) (.leaf 560618732)))) (.leaf (.split (.leaf 416896519) (.leaf 558767070)))) (.split (.leaf (.leaf 359726362)) (.leaf (.leaf 273608298)))) (.split (.leaf (.leaf 406910432)) (.leaf (.split (.leaf 347881821) (.leaf 578339620)))))

theorem h26_5_3 : Box.replay (testDisk 30) 26 5 21 p26_5_3 b26_5_3 = true := by decide +kernel


def p26_5_1 : Plan := .split p26_5_2 p26_5_3

theorem h26_5_1 : Box.replay (testDisk 30) 26 5 21 p26_5_1 b26_5_1 = true := by
  unfold p26_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h26_5_2, h26_5_3⟩


theorem ok26_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 26 5 (26-5) plan = true :=
  ⟨p26_5_1, h26_5_1⟩
def b26_6_1 : Box := Box.initial 26 6

def b26_6_2 : Box := (b26_6_1.contract 26 6).bisect.1


def p26_6_2 : Plan := (.split (.split (.split (.leaf (.leaf 297642866)) (.leaf (.leaf 200392488))) (.split (.split (.leaf (.leaf 377195060)) (.leaf (.leaf 471804688))) (.leaf (.leaf 378414527)))) (.split (.leaf (.leaf 332290232)) (.split (.leaf (.leaf 136704929)) (.leaf (.leaf 268499496)))))

theorem h26_6_2 : Box.replay (testDisk 30) 26 6 20 p26_6_2 b26_6_2 = true := by decide +kernel

def b26_6_3 : Box := (b26_6_1.contract 26 6).bisect.2


def p26_6_3 : Plan := (.split (.split (.leaf (.leaf 490093818)) (.split (.leaf (.leaf 485228139)) (.leaf (.leaf 340527566)))) (.split (.split (.leaf (.split (.split (.leaf 276683224) (.leaf 472818376)) (.leaf 506554100))) (.leaf (.leaf 279560370))) (.split (.leaf (.split (.split (.split (.leaf 145593768) (.leaf 335546048)) (.leaf 473513463)) (.leaf 516800192))) (.split (.leaf (.split (.split (.leaf 150816044) (.leaf 450124136)) (.leaf 510528520))) (.leaf (.leaf 339822616))))))

theorem h26_6_3 : Box.replay (testDisk 30) 26 6 20 p26_6_3 b26_6_3 = true := by decide +kernel


def p26_6_1 : Plan := .split p26_6_2 p26_6_3

theorem h26_6_1 : Box.replay (testDisk 30) 26 6 20 p26_6_1 b26_6_1 = true := by
  unfold p26_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h26_6_2, h26_6_3⟩


theorem ok26_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 26 6 (26-6) plan = true :=
  ⟨p26_6_1, h26_6_1⟩

end Borcea.DataRank.Replay
