import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b9_2_1 : Box := Box.initial 9 2

def b9_2_2 : Box := (b9_2_1.contract 9 2).bisect.1


def p9_2_2 : Plan := (.split (.split (.split (.leaf (.leaf 308937792)) (.split (.leaf (.split (.leaf 346375653) (.leaf 497061560))) (.split (.split (.leaf (.leaf 283234992)) (.leaf (.leaf 361460282))) (.leaf (.leaf 429547584))))) (.leaf (.leaf 414097074))) (.split (.split (.leaf (.split (.split (.split (.leaf 90411298) (.leaf 122068208)) (.leaf 149428361)) (.leaf 202567818))) (.split (.leaf (.split (.split (.split (.leaf 264603888) (.leaf 321212494)) (.leaf 368820340)) (.leaf 443857229))) (.leaf (.leaf 320848608)))) (.split (.leaf (.leaf 285809472)) (.leaf (.leaf 295230908)))))

theorem h9_2_2 : Box.replay (testDisk 30) 9 2 7 p9_2_2 b9_2_2 = true := by decide +kernel

def b9_2_3 : Box := (b9_2_1.contract 9 2).bisect.2

def b9_2_6 : Box := (b9_2_3.contract 9 2).bisect.1

def b9_2_12 : Box := (b9_2_6.contract 9 2).bisect.1


def p9_2_12 : Plan := (.split (.split (.split (.split (.leaf (.leaf 412934787)) (.leaf (.split (.leaf 480285504) (.leaf 635407054)))) (.leaf (.split (.leaf 474844637) (.leaf 637543950)))) (.leaf (.split (.split (.split (.leaf 421235576) (.leaf 481428628)) (.leaf 528291429)) (.leaf 598103176)))) (.split (.split (.leaf (.split (.leaf 533697960) (.leaf 725357920))) (.leaf (.split (.split (.leaf 467325308) (.leaf 627817082)) (.leaf 709362167)))) (.leaf (.leaf 687518143))))

theorem h9_2_12 : Box.replay (testDisk 30) 9 2 7 p9_2_12 b9_2_12 = true := by decide +kernel

def b9_2_13 : Box := (b9_2_6.contract 9 2).bisect.2


def p9_2_13 : Plan := (.split (.leaf (.split (.split (.leaf 385058595) (.leaf 520946053)) (.leaf 601400239))) (.split (.leaf (.split (.split (.split (.split (.leaf 405096232) (.leaf 479425092)) (.leaf 535005312)) (.leaf 611216807)) (.split (.leaf 703464040) (.leaf 772975876)))) (.leaf (.leaf 706532554))))

theorem h9_2_13 : Box.replay (testDisk 30) 9 2 7 p9_2_13 b9_2_13 = true := by decide +kernel


def p9_2_6 : Plan := .split p9_2_12 p9_2_13

theorem h9_2_6 : Box.replay (testDisk 30) 9 2 7 p9_2_6 b9_2_6 = true := by
  unfold p9_2_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_2_12, h9_2_13⟩

def b9_2_7 : Box := (b9_2_3.contract 9 2).bisect.2


def p9_2_7 : Plan := (.leaf (.split (.split (.split (.split (.leaf 432256248) (.leaf 463942144)) (.leaf 492166861)) (.leaf 540404035)) (.split (.leaf 609166080) (.leaf 656482240))))

theorem h9_2_7 : Box.replay (testDisk 30) 9 2 7 p9_2_7 b9_2_7 = true := by decide +kernel


def p9_2_3 : Plan := .split p9_2_6 p9_2_7

theorem h9_2_3 : Box.replay (testDisk 30) 9 2 7 p9_2_3 b9_2_3 = true := by
  unfold p9_2_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_2_6, h9_2_7⟩


def p9_2_1 : Plan := .split p9_2_2 p9_2_3

theorem h9_2_1 : Box.replay (testDisk 30) 9 2 7 p9_2_1 b9_2_1 = true := by
  unfold p9_2_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_2_2, h9_2_3⟩


theorem ok9_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 9 2 (9-2) plan = true :=
  ⟨p9_2_1, h9_2_1⟩
def b9_3_1 : Box := Box.initial 9 3

def b9_3_2 : Box := (b9_3_1.contract 9 3).bisect.1

def b9_3_4 : Box := (b9_3_2.contract 9 3).bisect.1

def b9_3_8 : Box := (b9_3_4.contract 9 3).bisect.1


def p9_3_8 : Plan := (.split (.split (.split (.leaf (.leaf 78619590)) (.split (.leaf (.split (.split (.split (.leaf 139798513) (.leaf 186362942)) (.leaf 228376056)) (.leaf 302961500))) (.leaf (.leaf 206384980)))) (.split (.leaf (.leaf 81817303)) (.leaf (.leaf 162628652)))) (.split (.leaf (.leaf 218799358)) (.split (.leaf (.leaf 181151288)) (.leaf (.leaf 158809700)))))

theorem h9_3_8 : Box.replay (testDisk 30) 9 3 6 p9_3_8 b9_3_8 = true := by decide +kernel

def b9_3_9 : Box := (b9_3_4.contract 9 3).bisect.2


def p9_3_9 : Plan := (.split (.split (.leaf (.leaf 320343612)) (.split (.leaf (.split (.split (.split (.leaf 223216052) (.leaf 289033874)) (.leaf 342463335)) (.leaf 429377030))) (.leaf (.leaf 464504314)))) (.split (.split (.leaf (.split (.split (.split (.leaf 191625056) (.leaf 254267164)) (.leaf 309420100)) (.leaf 394885554))) (.leaf (.leaf 375446295))) (.leaf (.leaf 356458888))))

theorem h9_3_9 : Box.replay (testDisk 30) 9 3 6 p9_3_9 b9_3_9 = true := by decide +kernel


def p9_3_4 : Plan := .split p9_3_8 p9_3_9

theorem h9_3_4 : Box.replay (testDisk 30) 9 3 6 p9_3_4 b9_3_4 = true := by
  unfold p9_3_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_8, h9_3_9⟩

def b9_3_5 : Box := (b9_3_2.contract 9 3).bisect.2


def p9_3_5 : Plan := (.split (.leaf (.leaf 110454857)) (.split (.split (.leaf (.leaf 117869244)) (.leaf (.leaf 334805176))) (.leaf (.leaf 308994216))))

theorem h9_3_5 : Box.replay (testDisk 30) 9 3 6 p9_3_5 b9_3_5 = true := by decide +kernel


def p9_3_2 : Plan := .split p9_3_4 p9_3_5

theorem h9_3_2 : Box.replay (testDisk 30) 9 3 6 p9_3_2 b9_3_2 = true := by
  unfold p9_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_4, h9_3_5⟩

def b9_3_3 : Box := (b9_3_1.contract 9 3).bisect.2

def b9_3_6 : Box := (b9_3_3.contract 9 3).bisect.1

def b9_3_12 : Box := (b9_3_6.contract 9 3).bisect.1

def b9_3_24 : Box := (b9_3_12.contract 9 3).bisect.1


def p9_3_24 : Plan := (.split (.split (.leaf (.leaf 227799608)) (.split (.split (.leaf (.leaf 219711054)) (.leaf (.split (.leaf 161117284) (.leaf 353121692)))) (.leaf (.split (.split (.leaf 161899825) (.leaf 268660856)) (.leaf 352555120))))) (.split (.leaf (.leaf 102210076)) (.split (.leaf (.split (.leaf 140881184) (.leaf 338968792))) (.leaf (.split (.leaf 126632448) (.leaf 321839737))))))

theorem h9_3_24 : Box.replay (testDisk 30) 9 3 6 p9_3_24 b9_3_24 = true := by decide +kernel

def b9_3_25 : Box := (b9_3_12.contract 9 3).bisect.2


def p9_3_25 : Plan := (.split (.split (.leaf (.leaf 243613344)) (.leaf (.split (.leaf 170596989) (.leaf 353937556)))) (.split (.leaf (.leaf 122300456)) (.split (.leaf (.split (.split (.leaf 111547316) (.leaf 220886229)) (.leaf 305684753))) (.split (.leaf (.leaf 124696733)) (.leaf (.leaf 102054976))))))

theorem h9_3_25 : Box.replay (testDisk 30) 9 3 6 p9_3_25 b9_3_25 = true := by decide +kernel


def p9_3_12 : Plan := .split p9_3_24 p9_3_25

theorem h9_3_12 : Box.replay (testDisk 30) 9 3 6 p9_3_12 b9_3_12 = true := by
  unfold p9_3_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_24, h9_3_25⟩

def b9_3_13 : Box := (b9_3_6.contract 9 3).bisect.2


def p9_3_13 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 215869546) (.leaf 441779820))) (.leaf (.split (.leaf 201943478) (.leaf 427291738)))) (.leaf (.leaf 485299256))) (.leaf (.leaf 474474628))) (.split (.split (.split (.split (.split (.leaf (.leaf 204149213)) (.leaf (.leaf 225882399))) (.split (.leaf (.leaf 203955692)) (.leaf (.leaf 520625959)))) (.split (.split (.leaf (.leaf 206633144)) (.leaf (.leaf 208218138))) (.split (.leaf (.leaf 188526334)) (.leaf (.leaf 456070252))))) (.leaf (.leaf 394508525))) (.leaf (.leaf 378511250))))

theorem h9_3_13 : Box.replay (testDisk 30) 9 3 6 p9_3_13 b9_3_13 = true := by decide +kernel


def p9_3_6 : Plan := .split p9_3_12 p9_3_13

theorem h9_3_6 : Box.replay (testDisk 30) 9 3 6 p9_3_6 b9_3_6 = true := by
  unfold p9_3_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_12, h9_3_13⟩

def b9_3_7 : Box := (b9_3_3.contract 9 3).bisect.2


def p9_3_7 : Plan := (.split (.split (.split (.leaf (.leaf 86096008)) (.leaf (.leaf 445408818))) (.leaf (.leaf 427267823))) (.split (.split (.split (.leaf (.leaf 58065560)) (.leaf (.leaf 41100733))) (.leaf (.leaf 355445060))) (.leaf (.leaf 323933056))))

theorem h9_3_7 : Box.replay (testDisk 30) 9 3 6 p9_3_7 b9_3_7 = true := by decide +kernel


def p9_3_3 : Plan := .split p9_3_6 p9_3_7

theorem h9_3_3 : Box.replay (testDisk 30) 9 3 6 p9_3_3 b9_3_3 = true := by
  unfold p9_3_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_6, h9_3_7⟩


def p9_3_1 : Plan := .split p9_3_2 p9_3_3

theorem h9_3_1 : Box.replay (testDisk 30) 9 3 6 p9_3_1 b9_3_1 = true := by
  unfold p9_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h9_3_2, h9_3_3⟩


theorem ok9_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 9 3 (9-3) plan = true :=
  ⟨p9_3_1, h9_3_1⟩

end Borcea.Far.Replay
