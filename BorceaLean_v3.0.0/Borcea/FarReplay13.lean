import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b13_2_1 : Box := Box.initial 13 2


def p13_2_1 : Plan := (.split (.split (.leaf (.leaf 412979246)) (.split (.split (.leaf (.split (.leaf 419153107) (.leaf 627853952))) (.leaf (.split (.split (.leaf 521658503) (.leaf 659887232)) (.split (.leaf 733620482) (.leaf 791917199))))) (.split (.leaf (.leaf 432856338)) (.leaf (.leaf 564773396))))) (.split (.leaf (.leaf 181917920)) (.leaf (.split (.split (.leaf 342257534) (.leaf 433097690)) (.leaf 502421932)))))

theorem h13_2_1 : Box.replay (testDisk 30) 13 2 11 p13_2_1 b13_2_1 = true := by decide +kernel


theorem ok13_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 13 2 (13-2) plan = true :=
  ⟨p13_2_1, h13_2_1⟩
def b13_3_1 : Box := Box.initial 13 3

def b13_3_2 : Box := (b13_3_1.contract 13 3).bisect.1

def b13_3_4 : Box := (b13_3_2.contract 13 3).bisect.1


def p13_3_4 : Plan := (.split (.split (.leaf (.leaf 419421169)) (.split (.split (.split (.leaf (.leaf 473545461)) (.leaf (.split (.leaf 435960301) (.leaf 546126074)))) (.split (.leaf (.leaf 393649888)) (.leaf (.split (.leaf 425769188) (.leaf 540557472))))) (.leaf (.leaf 502804452)))) (.split (.leaf (.leaf 228160430)) (.split (.split (.split (.leaf (.leaf 376299892)) (.leaf (.leaf 415309948))) (.leaf (.split (.split (.leaf 333111225) (.leaf 436881268)) (.leaf 509847863)))) (.leaf (.leaf 364192026)))))

theorem h13_3_4 : Box.replay (testDisk 30) 13 3 10 p13_3_4 b13_3_4 = true := by decide +kernel

def b13_3_5 : Box := (b13_3_2.contract 13 3).bisect.2

def b13_3_10 : Box := (b13_3_5.contract 13 3).bisect.1

def b13_3_20 : Box := (b13_3_10.contract 13 3).bisect.1

def b13_3_40 : Box := (b13_3_20.contract 13 3).bisect.1

def b13_3_80 : Box := (b13_3_40.contract 13 3).bisect.1

def b13_3_160 : Box := (b13_3_80.contract 13 3).bisect.1


def p13_3_160 : Plan := (.split (.split (.split (.leaf (.split (.leaf 457506260) (.leaf 580518726))) (.leaf (.split (.split (.leaf 376255493) (.leaf 528480426)) (.leaf 585580341)))) (.split (.leaf (.leaf 464996536)) (.leaf (.split (.leaf 377167856) (.leaf 582990596))))) (.leaf (.split (.leaf 442210044) (.leaf 603851520))))

theorem h13_3_160 : Box.replay (testDisk 30) 13 3 10 p13_3_160 b13_3_160 = true := by decide +kernel

def b13_3_161 : Box := (b13_3_80.contract 13 3).bisect.2

def b13_3_322 : Box := (b13_3_161.contract 13 3).bisect.1


def p13_3_322 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 334655862) (.leaf 463063184)) (.leaf 533241379)) (.leaf 597364121))) (.leaf (.split (.leaf 386369468) (.leaf 612335610)))) (.leaf (.split (.split (.split (.leaf 335148314) (.leaf 477629894)) (.leaf 546403506)) (.leaf 615580625)))) (.split (.leaf (.split (.split (.leaf 328501447) (.leaf 534821154)) (.leaf 598360742))) (.leaf (.leaf 567324915))))

theorem h13_3_322 : Box.replay (testDisk 30) 13 3 10 p13_3_322 b13_3_322 = true := by decide +kernel

def b13_3_323 : Box := (b13_3_161.contract 13 3).bisect.2


def p13_3_323 : Plan := (.split (.leaf (.split (.split (.split (.leaf 365262661) (.leaf 484656559)) (.leaf 554267672)) (.split (.leaf 614745070) (.leaf 667218160)))) (.leaf (.split (.split (.split (.leaf 322693708) (.leaf 455160772)) (.leaf 538824035)) (.leaf 603431232))))

theorem h13_3_323 : Box.replay (testDisk 30) 13 3 10 p13_3_323 b13_3_323 = true := by decide +kernel


def p13_3_161 : Plan := .split p13_3_322 p13_3_323

theorem h13_3_161 : Box.replay (testDisk 30) 13 3 10 p13_3_161 b13_3_161 = true := by
  unfold p13_3_161
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_322, h13_3_323⟩


def p13_3_80 : Plan := .split p13_3_160 p13_3_161

theorem h13_3_80 : Box.replay (testDisk 30) 13 3 10 p13_3_80 b13_3_80 = true := by
  unfold p13_3_80
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_160, h13_3_161⟩

def b13_3_81 : Box := (b13_3_40.contract 13 3).bisect.2


def p13_3_81 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 345188836) (.leaf 441407407)) (.leaf 511428388)) (.leaf 566871623))) (.leaf (.split (.leaf 408379344) (.leaf 583169060)))) (.leaf (.split (.split (.split (.leaf 336367080) (.leaf 477543592)) (.leaf 544983404)) (.leaf 614486672))))

theorem h13_3_81 : Box.replay (testDisk 30) 13 3 10 p13_3_81 b13_3_81 = true := by decide +kernel


def p13_3_40 : Plan := .split p13_3_80 p13_3_81

theorem h13_3_40 : Box.replay (testDisk 30) 13 3 10 p13_3_40 b13_3_40 = true := by
  unfold p13_3_40
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_80, h13_3_81⟩

def b13_3_41 : Box := (b13_3_20.contract 13 3).bisect.2


def p13_3_41 : Plan := (.split (.split (.leaf (.leaf 482739969)) (.leaf (.split (.split (.leaf 360867865) (.leaf 544145232)) (.leaf 603423520)))) (.split (.leaf (.leaf 431952440)) (.leaf (.split (.split (.leaf 299110584) (.leaf 509821512)) (.leaf 586723185)))))

theorem h13_3_41 : Box.replay (testDisk 30) 13 3 10 p13_3_41 b13_3_41 = true := by decide +kernel


def p13_3_20 : Plan := .split p13_3_40 p13_3_41

theorem h13_3_20 : Box.replay (testDisk 30) 13 3 10 p13_3_20 b13_3_20 = true := by
  unfold p13_3_20
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_40, h13_3_41⟩

def b13_3_21 : Box := (b13_3_10.contract 13 3).bisect.2


def p13_3_21 : Plan := (.split (.split (.leaf (.split (.leaf 563064096) (.leaf 733205212))) (.leaf (.split (.split (.leaf 404303020) (.leaf 577803760)) (.leaf 650959751)))) (.split (.split (.leaf (.split (.split (.split (.leaf 325076701) (.leaf 467379221)) (.leaf 551790712)) (.leaf 618024616))) (.leaf (.leaf 567567340))) (.leaf (.leaf 563595310))))

theorem h13_3_21 : Box.replay (testDisk 30) 13 3 10 p13_3_21 b13_3_21 = true := by decide +kernel


def p13_3_10 : Plan := .split p13_3_20 p13_3_21

theorem h13_3_10 : Box.replay (testDisk 30) 13 3 10 p13_3_10 b13_3_10 = true := by
  unfold p13_3_10
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_20, h13_3_21⟩

def b13_3_11 : Box := (b13_3_5.contract 13 3).bisect.2


def p13_3_11 : Plan := (.split (.leaf (.leaf 476362334)) (.split (.split (.leaf (.leaf 428419389)) (.leaf (.leaf 567567340))) (.leaf (.leaf 615740575))))

theorem h13_3_11 : Box.replay (testDisk 30) 13 3 10 p13_3_11 b13_3_11 = true := by decide +kernel


def p13_3_5 : Plan := .split p13_3_10 p13_3_11

theorem h13_3_5 : Box.replay (testDisk 30) 13 3 10 p13_3_5 b13_3_5 = true := by
  unfold p13_3_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_10, h13_3_11⟩


def p13_3_2 : Plan := .split p13_3_4 p13_3_5

theorem h13_3_2 : Box.replay (testDisk 30) 13 3 10 p13_3_2 b13_3_2 = true := by
  unfold p13_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_4, h13_3_5⟩

def b13_3_3 : Box := (b13_3_1.contract 13 3).bisect.2


def p13_3_3 : Plan := (.split (.split (.split (.split (.leaf (.leaf 220241776)) (.leaf (.leaf 210730003))) (.leaf (.leaf 262918424))) (.leaf (.split (.leaf 303459554) (.leaf 488682008)))) (.leaf (.leaf 175899512)))

theorem h13_3_3 : Box.replay (testDisk 30) 13 3 10 p13_3_3 b13_3_3 = true := by decide +kernel


def p13_3_1 : Plan := .split p13_3_2 p13_3_3

theorem h13_3_1 : Box.replay (testDisk 30) 13 3 10 p13_3_1 b13_3_1 = true := by
  unfold p13_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_3_2, h13_3_3⟩


theorem ok13_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 13 3 (13-3) plan = true :=
  ⟨p13_3_1, h13_3_1⟩
def b13_4_1 : Box := Box.initial 13 4

def b13_4_2 : Box := (b13_4_1.contract 13 4).bisect.1

def b13_4_4 : Box := (b13_4_2.contract 13 4).bisect.1

def b13_4_8 : Box := (b13_4_4.contract 13 4).bisect.1


def p13_4_8 : Plan := (.split (.split (.split (.leaf (.leaf 201016558)) (.split (.leaf (.leaf 119469784)) (.leaf (.leaf 152534892)))) (.leaf (.leaf 245955728))) (.split (.split (.split (.split (.split (.leaf (.split (.leaf 256952398) (.leaf 426610544))) (.leaf (.leaf 245291617))) (.leaf (.leaf 301658512))) (.split (.split (.leaf (.leaf 289673955)) (.leaf (.leaf 325263792))) (.leaf (.split (.split (.leaf 291188904) (.leaf 406255816)) (.leaf 485718912))))) (.split (.leaf (.leaf 261224680)) (.leaf (.leaf 245068221)))) (.split (.split (.leaf (.leaf 311998553)) (.leaf (.split (.leaf 278005676) (.leaf 472031464)))) (.split (.leaf (.leaf 223771992)) (.leaf (.leaf 251605163))))))

theorem h13_4_8 : Box.replay (testDisk 30) 13 4 9 p13_4_8 b13_4_8 = true := by decide +kernel

def b13_4_9 : Box := (b13_4_4.contract 13 4).bisect.2


def p13_4_9 : Plan := (.split (.leaf (.split (.split (.split (.leaf 89971413) (.leaf 129978014)) (.leaf 167699398)) (.leaf 233305040))) (.split (.leaf (.leaf 121771816)) (.leaf (.leaf 180206644))))

theorem h13_4_9 : Box.replay (testDisk 30) 13 4 9 p13_4_9 b13_4_9 = true := by decide +kernel


def p13_4_4 : Plan := .split p13_4_8 p13_4_9

theorem h13_4_4 : Box.replay (testDisk 30) 13 4 9 p13_4_4 b13_4_4 = true := by
  unfold p13_4_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_4_8, h13_4_9⟩

def b13_4_5 : Box := (b13_4_2.contract 13 4).bisect.2


def p13_4_5 : Plan := (.split (.split (.leaf (.leaf 194494069)) (.split (.split (.leaf (.split (.split (.leaf 264626378) (.leaf 370716016)) (.leaf 453200214))) (.split (.leaf (.leaf 191062544)) (.leaf (.leaf 220208062)))) (.split (.leaf (.leaf 283958390)) (.split (.leaf (.leaf 186538734)) (.leaf (.leaf 188627504)))))) (.split (.split (.leaf (.leaf 67876416)) (.split (.leaf (.leaf 73493313)) (.leaf (.split (.split (.leaf 31725915) (.leaf 101615213)) (.leaf 164120439))))) (.split (.leaf (.leaf 432801753)) (.leaf (.split (.leaf 113841056) (.leaf 334165736))))))

theorem h13_4_5 : Box.replay (testDisk 30) 13 4 9 p13_4_5 b13_4_5 = true := by decide +kernel


def p13_4_2 : Plan := .split p13_4_4 p13_4_5

theorem h13_4_2 : Box.replay (testDisk 30) 13 4 9 p13_4_2 b13_4_2 = true := by
  unfold p13_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_4_4, h13_4_5⟩

def b13_4_3 : Box := (b13_4_1.contract 13 4).bisect.2

def b13_4_6 : Box := (b13_4_3.contract 13 4).bisect.1


def p13_4_6 : Plan := (.split (.split (.leaf (.leaf 477620386)) (.leaf (.split (.split (.leaf 320018100) (.leaf 447124135)) (.leaf 500857847)))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 285166309) (.leaf 324606714)) (.leaf 359393600)) (.leaf 420037712)) (.leaf 493468644))) (.leaf (.leaf 330057548))) (.leaf (.split (.split (.leaf 353073385) (.leaf 486062462)) (.leaf 516728848)))))

theorem h13_4_6 : Box.replay (testDisk 30) 13 4 9 p13_4_6 b13_4_6 = true := by decide +kernel

def b13_4_7 : Box := (b13_4_3.contract 13 4).bisect.2


def p13_4_7 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 251387884) (.leaf 386518462)) (.leaf 479748259))) (.leaf (.split (.split (.split (.leaf 277979560) (.leaf 363275849)) (.leaf 428746214)) (.leaf 499221088)))) (.split (.leaf (.split (.leaf 247215381) (.leaf 467650576))) (.leaf (.split (.split (.leaf 249241252) (.leaf 398818726)) (.leaf 491298867))))) (.split (.leaf (.leaf 470411744)) (.split (.leaf (.leaf 221543183)) (.leaf (.leaf 513815260))))) (.split (.leaf (.leaf 479385094)) (.split (.leaf (.split (.split (.leaf 272615843) (.leaf 439693604)) (.leaf 505427074))) (.leaf (.leaf 488055528)))))

theorem h13_4_7 : Box.replay (testDisk 30) 13 4 9 p13_4_7 b13_4_7 = true := by decide +kernel


def p13_4_3 : Plan := .split p13_4_6 p13_4_7

theorem h13_4_3 : Box.replay (testDisk 30) 13 4 9 p13_4_3 b13_4_3 = true := by
  unfold p13_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_4_6, h13_4_7⟩


def p13_4_1 : Plan := .split p13_4_2 p13_4_3

theorem h13_4_1 : Box.replay (testDisk 30) 13 4 9 p13_4_1 b13_4_1 = true := by
  unfold p13_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h13_4_2, h13_4_3⟩


theorem ok13_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 13 4 (13-4) plan = true :=
  ⟨p13_4_1, h13_4_1⟩

end Borcea.Far.Replay
