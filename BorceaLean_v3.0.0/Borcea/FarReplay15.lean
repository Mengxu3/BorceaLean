import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b15_2_1 : Box := Box.initial 15 2


def p15_2_1 : Plan := (.split (.split (.leaf (.leaf 440010696)) (.split (.split (.leaf (.leaf 496096756)) (.leaf (.leaf 588204310))) (.leaf (.split (.split (.leaf 367510492) (.leaf 512963487)) (.leaf 603452175))))) (.split (.leaf (.leaf 218592108)) (.leaf (.split (.leaf 314173452) (.leaf 484089224)))))

theorem h15_2_1 : Box.replay (testDisk 30) 15 2 13 p15_2_1 b15_2_1 = true := by decide +kernel


theorem ok15_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 15 2 (15-2) plan = true :=
  ⟨p15_2_1, h15_2_1⟩
def b15_3_1 : Box := Box.initial 15 3

def b15_3_2 : Box := (b15_3_1.contract 15 3).bisect.1

def b15_3_4 : Box := (b15_3_2.contract 15 3).bisect.1


def p15_3_4 : Plan := (.split (.split (.leaf (.leaf 495508018)) (.leaf (.split (.split (.split (.leaf 367345292) (.leaf 431690220)) (.leaf 482665540)) (.leaf 532067512)))) (.split (.leaf (.leaf 313734734)) (.split (.split (.leaf (.split (.leaf 399737879) (.leaf 524385444))) (.leaf (.leaf 395445568))) (.leaf (.leaf 444295590)))))

theorem h15_3_4 : Box.replay (testDisk 30) 15 3 12 p15_3_4 b15_3_4 = true := by decide +kernel

def b15_3_5 : Box := (b15_3_2.contract 15 3).bisect.2

def b15_3_10 : Box := (b15_3_5.contract 15 3).bisect.1

def b15_3_20 : Box := (b15_3_10.contract 15 3).bisect.1


def p15_3_20 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 378769696) (.leaf 471944054)) (.leaf 520808337)) (.leaf 576094614))) (.leaf (.split (.split (.split (.leaf 375270048) (.leaf 493042158)) (.leaf 547355888)) (.split (.leaf 610302294) (.leaf 662672220))))) (.split (.leaf (.split (.split (.leaf 341665474) (.leaf 517937334)) (.leaf 574509703))) (.leaf (.split (.leaf 391991274) (.leaf 620544526))))) (.leaf (.split (.split (.leaf 392536234) (.leaf 552202726)) (.leaf 608848629))))

theorem h15_3_20 : Box.replay (testDisk 30) 15 3 12 p15_3_20 b15_3_20 = true := by decide +kernel

def b15_3_21 : Box := (b15_3_10.contract 15 3).bisect.2


def p15_3_21 : Plan := (.split (.leaf (.split (.split (.split (.leaf 398809642) (.leaf 535745388)) (.leaf 581588960)) (.split (.leaf 656294768) (.leaf 717334802)))) (.leaf (.split (.split (.split (.leaf 391545338) (.leaf 524503228)) (.leaf 581459728)) (.split (.leaf 650985844) (.leaf 708654340)))))

theorem h15_3_21 : Box.replay (testDisk 30) 15 3 12 p15_3_21 b15_3_21 = true := by decide +kernel


def p15_3_10 : Plan := .split p15_3_20 p15_3_21

theorem h15_3_10 : Box.replay (testDisk 30) 15 3 12 p15_3_10 b15_3_10 = true := by
  unfold p15_3_10
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_3_20, h15_3_21⟩

def b15_3_11 : Box := (b15_3_5.contract 15 3).bisect.2


def p15_3_11 : Plan := (.split (.leaf (.split (.leaf 336819784) (.leaf 584319052))) (.leaf (.split (.split (.leaf 309269065) (.leaf 504788475)) (.leaf 583921058))))

theorem h15_3_11 : Box.replay (testDisk 30) 15 3 12 p15_3_11 b15_3_11 = true := by decide +kernel


def p15_3_5 : Plan := .split p15_3_10 p15_3_11

theorem h15_3_5 : Box.replay (testDisk 30) 15 3 12 p15_3_5 b15_3_5 = true := by
  unfold p15_3_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_3_10, h15_3_11⟩


def p15_3_2 : Plan := .split p15_3_4 p15_3_5

theorem h15_3_2 : Box.replay (testDisk 30) 15 3 12 p15_3_2 b15_3_2 = true := by
  unfold p15_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_3_4, h15_3_5⟩

def b15_3_3 : Box := (b15_3_1.contract 15 3).bisect.2


def p15_3_3 : Plan := (.split (.split (.leaf (.leaf 138586644)) (.leaf (.leaf 374625383))) (.leaf (.leaf 236836353)))

theorem h15_3_3 : Box.replay (testDisk 30) 15 3 12 p15_3_3 b15_3_3 = true := by decide +kernel


def p15_3_1 : Plan := .split p15_3_2 p15_3_3

theorem h15_3_1 : Box.replay (testDisk 30) 15 3 12 p15_3_1 b15_3_1 = true := by
  unfold p15_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_3_2, h15_3_3⟩


theorem ok15_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 15 3 (15-3) plan = true :=
  ⟨p15_3_1, h15_3_1⟩
def b15_4_1 : Box := Box.initial 15 4

def b15_4_2 : Box := (b15_4_1.contract 15 4).bisect.1

def b15_4_4 : Box := (b15_4_2.contract 15 4).bisect.1

def b15_4_8 : Box := (b15_4_4.contract 15 4).bisect.1

def b15_4_16 : Box := (b15_4_8.contract 15 4).bisect.1


def p15_4_16 : Plan := (.split (.leaf (.leaf 309027574)) (.split (.split (.leaf (.leaf 164321390)) (.leaf (.leaf 205668600))) (.leaf (.leaf 315737120))))

theorem h15_4_16 : Box.replay (testDisk 30) 15 4 11 p15_4_16 b15_4_16 = true := by decide +kernel

def b15_4_17 : Box := (b15_4_8.contract 15 4).bisect.2


def p15_4_17 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 270576772) (.leaf 297400714)) (.leaf 323304656)) (.leaf 369708832)) (.leaf 448102362))) (.split (.split (.split (.leaf (.leaf 392310280)) (.leaf (.leaf 401821039))) (.leaf (.leaf 455479692))) (.leaf (.leaf 365181543)))) (.leaf (.split (.leaf 394138569) (.leaf 513806553)))) (.split (.leaf (.split (.split (.leaf 290687410) (.leaf 402127243)) (.leaf 484388896))) (.leaf (.split (.split (.leaf 289096230) (.leaf 403731709)) (.leaf 486493952)))))

theorem h15_4_17 : Box.replay (testDisk 30) 15 4 11 p15_4_17 b15_4_17 = true := by decide +kernel


def p15_4_8 : Plan := .split p15_4_16 p15_4_17

theorem h15_4_8 : Box.replay (testDisk 30) 15 4 11 p15_4_8 b15_4_8 = true := by
  unfold p15_4_8
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_16, h15_4_17⟩

def b15_4_9 : Box := (b15_4_4.contract 15 4).bisect.2


def p15_4_9 : Plan := (.split (.leaf (.leaf 325988224)) (.split (.leaf (.leaf 408838220)) (.leaf (.split (.split (.leaf 265222396) (.leaf 376722180)) (.leaf 460713274)))))

theorem h15_4_9 : Box.replay (testDisk 30) 15 4 11 p15_4_9 b15_4_9 = true := by decide +kernel


def p15_4_4 : Plan := .split p15_4_8 p15_4_9

theorem h15_4_4 : Box.replay (testDisk 30) 15 4 11 p15_4_4 b15_4_4 = true := by
  unfold p15_4_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_8, h15_4_9⟩

def b15_4_5 : Box := (b15_4_2.contract 15 4).bisect.2


def p15_4_5 : Plan := (.split (.split (.leaf (.leaf 145167612)) (.leaf (.leaf 268720868))) (.split (.leaf (.leaf 97898917)) (.leaf (.leaf 212276230))))

theorem h15_4_5 : Box.replay (testDisk 30) 15 4 11 p15_4_5 b15_4_5 = true := by decide +kernel


def p15_4_2 : Plan := .split p15_4_4 p15_4_5

theorem h15_4_2 : Box.replay (testDisk 30) 15 4 11 p15_4_2 b15_4_2 = true := by
  unfold p15_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_4, h15_4_5⟩

def b15_4_3 : Box := (b15_4_1.contract 15 4).bisect.2

def b15_4_6 : Box := (b15_4_3.contract 15 4).bisect.1


def p15_4_6 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 417740436) (.leaf 528881686))) (.leaf (.split (.split (.leaf 377198199) (.leaf 503218546)) (.leaf 539102588)))) (.leaf (.leaf 434525464))) (.split (.split (.leaf (.leaf 431965965)) (.leaf (.leaf 397655360))) (.leaf (.leaf 401830912)))) (.split (.leaf (.leaf 478163585)) (.split (.leaf (.split (.split (.leaf 296281060) (.leaf 494534378)) (.leaf 536681201))) (.leaf (.leaf 493514824)))))

theorem h15_4_6 : Box.replay (testDisk 30) 15 4 11 p15_4_6 b15_4_6 = true := by decide +kernel

def b15_4_7 : Box := (b15_4_3.contract 15 4).bisect.2

def b15_4_14 : Box := (b15_4_7.contract 15 4).bisect.1


def p15_4_14 : Plan := (.split (.split (.split (.leaf (.leaf 376722180)) (.split (.split (.leaf (.split (.split (.split (.leaf 267521060) (.leaf 390903728)) (.leaf 478562188)) (.leaf 530077484))) (.leaf (.split (.split (.leaf 284349818) (.leaf 477383504)) (.leaf 527969808)))) (.leaf (.split (.leaf 290636760) (.leaf 527425032))))) (.split (.leaf (.leaf 388975787)) (.leaf (.split (.split (.leaf 258981439) (.leaf 450797904)) (.leaf 518426611))))) (.split (.leaf (.leaf 377270848)) (.leaf (.split (.split (.leaf 250442745) (.leaf 424585792)) (.leaf 506544039)))))

theorem h15_4_14 : Box.replay (testDisk 30) 15 4 11 p15_4_14 b15_4_14 = true := by decide +kernel

def b15_4_15 : Box := (b15_4_7.contract 15 4).bisect.2


def p15_4_15 : Plan := (.split (.split (.split (.leaf (.leaf 435227102)) (.leaf (.split (.split (.split (.split (.leaf 189401728) (.leaf 280291152)) (.leaf 357252512)) (.leaf 470270601)) (.leaf 535717599)))) (.leaf (.leaf 529279568))) (.split (.split (.split (.split (.leaf (.split (.leaf 255806915) (.leaf 535312464))) (.leaf (.leaf 368523744))) (.split (.leaf (.leaf 274161120)) (.leaf (.split (.split (.leaf 199188169) (.leaf 471379960)) (.leaf 536452992))))) (.leaf (.leaf 487131906))) (.leaf (.leaf 473776593))))

theorem h15_4_15 : Box.replay (testDisk 30) 15 4 11 p15_4_15 b15_4_15 = true := by decide +kernel


def p15_4_7 : Plan := .split p15_4_14 p15_4_15

theorem h15_4_7 : Box.replay (testDisk 30) 15 4 11 p15_4_7 b15_4_7 = true := by
  unfold p15_4_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_14, h15_4_15⟩


def p15_4_3 : Plan := .split p15_4_6 p15_4_7

theorem h15_4_3 : Box.replay (testDisk 30) 15 4 11 p15_4_3 b15_4_3 = true := by
  unfold p15_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_6, h15_4_7⟩


def p15_4_1 : Plan := .split p15_4_2 p15_4_3

theorem h15_4_1 : Box.replay (testDisk 30) 15 4 11 p15_4_1 b15_4_1 = true := by
  unfold p15_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_4_2, h15_4_3⟩


theorem ok15_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 15 4 (15-4) plan = true :=
  ⟨p15_4_1, h15_4_1⟩
def b15_5_1 : Box := Box.initial 15 5

def b15_5_2 : Box := (b15_5_1.contract 15 5).bisect.1


def p15_5_2 : Plan := (.split (.leaf (.leaf 50209104)) (.split (.leaf (.leaf 27975011)) (.leaf (.leaf 60920732))))

theorem h15_5_2 : Box.replay (testDisk 30) 15 5 10 p15_5_2 b15_5_2 = true := by decide +kernel

def b15_5_3 : Box := (b15_5_1.contract 15 5).bisect.2

def b15_5_6 : Box := (b15_5_3.contract 15 5).bisect.1


def p15_5_6 : Plan := (.split (.split (.split (.split (.leaf (.leaf 75427334)) (.leaf (.leaf 14342228))) (.split (.leaf (.leaf 42834919)) (.leaf (.leaf 38732742)))) (.split (.leaf (.leaf 35332290)) (.split (.leaf (.leaf 68087723)) (.split (.leaf (.leaf 41142870)) (.leaf (.leaf 28501620)))))) (.split (.split (.leaf (.leaf 387701452)) (.leaf (.leaf 19395088))) (.split (.split (.split (.leaf (.leaf 7655992)) (.split (.leaf (.leaf 11723005)) (.leaf (.leaf 24556836)))) (.leaf (.leaf 166814944))) (.leaf (.leaf 191740636)))))

theorem h15_5_6 : Box.replay (testDisk 30) 15 5 10 p15_5_6 b15_5_6 = true := by decide +kernel

def b15_5_7 : Box := (b15_5_3.contract 15 5).bisect.2


def p15_5_7 : Plan := (.split (.leaf (.split (.leaf 66690908) (.leaf 251737676))) (.split (.split (.split (.leaf (.leaf 68075776)) (.leaf (.split (.split (.leaf 55675092) (.leaf 149702312)) (.leaf 231038935)))) (.leaf (.leaf 220139888))) (.leaf (.leaf 239674796))))

theorem h15_5_7 : Box.replay (testDisk 30) 15 5 10 p15_5_7 b15_5_7 = true := by decide +kernel


def p15_5_3 : Plan := .split p15_5_6 p15_5_7

theorem h15_5_3 : Box.replay (testDisk 30) 15 5 10 p15_5_3 b15_5_3 = true := by
  unfold p15_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_5_6, h15_5_7⟩


def p15_5_1 : Plan := .split p15_5_2 p15_5_3

theorem h15_5_1 : Box.replay (testDisk 30) 15 5 10 p15_5_1 b15_5_1 = true := by
  unfold p15_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h15_5_2, h15_5_3⟩


theorem ok15_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 15 5 (15-5) plan = true :=
  ⟨p15_5_1, h15_5_1⟩

end Borcea.Far.Replay
