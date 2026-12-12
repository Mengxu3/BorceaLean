import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b18_2_1 : Box := Box.initial 18 2


def p18_2_1 : Plan := (.split (.split (.leaf (.leaf 485041596)) (.split (.leaf (.split (.split (.split (.leaf 512697356) (.leaf 583569076)) (.leaf 635349875)) (.split (.split (.leaf 705333968) (.leaf 730863422)) (.split (.split (.leaf 754486656) (.leaf 765889818)) (.split (.leaf 777112733) (.leaf 787516111)))))) (.leaf (.split (.leaf 413038862) (.leaf 617303593))))) (.split (.leaf (.leaf 258019660)) (.leaf (.leaf 335002304))))

theorem h18_2_1 : Box.replay (testDisk 30) 18 2 16 p18_2_1 b18_2_1 = true := by decide +kernel


theorem ok18_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 18 2 (18-2) plan = true :=
  ⟨p18_2_1, h18_2_1⟩
def b18_3_1 : Box := Box.initial 18 3

def b18_3_2 : Box := (b18_3_1.contract 18 3).bisect.1

def b18_3_4 : Box := (b18_3_2.contract 18 3).bisect.1


def p18_3_4 : Plan := (.split (.leaf (.split (.leaf 486939871) (.leaf 580275424))) (.split (.leaf (.leaf 438194456)) (.leaf (.split (.split (.split (.leaf 278475513) (.leaf 349013810)) (.leaf 409443276)) (.leaf 499963995)))))

theorem h18_3_4 : Box.replay (testDisk 30) 18 3 15 p18_3_4 b18_3_4 = true := by decide +kernel

def b18_3_5 : Box := (b18_3_2.contract 18 3).bisect.2


def p18_3_5 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 488039808) (.leaf 569273562)) (.split (.leaf 625797020) (.leaf 672587420)))) (.leaf (.split (.split (.leaf 439716818) (.leaf 554030412)) (.split (.leaf 611446672) (.leaf 658606919))))) (.leaf (.split (.split (.leaf 487802701) (.leaf 610162480)) (.split (.split (.leaf 683666526) (.leaf 714679752)) (.split (.leaf 742944414) (.split (.leaf 768764672) (.leaf 780886761))))))) (.leaf (.split (.split (.leaf 381197927) (.leaf 545445931)) (.leaf 601329536))))

theorem h18_3_5 : Box.replay (testDisk 30) 18 3 15 p18_3_5 b18_3_5 = true := by decide +kernel


def p18_3_2 : Plan := .split p18_3_4 p18_3_5

theorem h18_3_2 : Box.replay (testDisk 30) 18 3 15 p18_3_2 b18_3_2 = true := by
  unfold p18_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_3_4, h18_3_5⟩

def b18_3_3 : Box := (b18_3_1.contract 18 3).bisect.2


def p18_3_3 : Plan := (.split (.split (.leaf (.leaf 209954114)) (.leaf (.leaf 440176656))) (.leaf (.leaf 307066800)))

theorem h18_3_3 : Box.replay (testDisk 30) 18 3 15 p18_3_3 b18_3_3 = true := by decide +kernel


def p18_3_1 : Plan := .split p18_3_2 p18_3_3

theorem h18_3_1 : Box.replay (testDisk 30) 18 3 15 p18_3_1 b18_3_1 = true := by
  unfold p18_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_3_2, h18_3_3⟩


theorem ok18_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 18 3 (18-3) plan = true :=
  ⟨p18_3_1, h18_3_1⟩
def b18_4_1 : Box := Box.initial 18 4

def b18_4_2 : Box := (b18_4_1.contract 18 4).bisect.1

def b18_4_4 : Box := (b18_4_2.contract 18 4).bisect.1


def p18_4_4 : Plan := (.split (.leaf (.leaf 284279536)) (.split (.split (.split (.leaf (.leaf 464842184)) (.split (.split (.split (.leaf (.leaf 484953828)) (.split (.split (.leaf (.split (.split (.leaf 411874282) (.leaf 518621596)) (.leaf 556670867))) (.leaf (.split (.leaf 432783592) (.leaf 558164920)))) (.leaf (.leaf 505081824)))) (.split (.leaf (.leaf 482018168)) (.leaf (.split (.leaf 380905168) (.leaf 543734848))))) (.leaf (.leaf 450297446)))) (.split (.leaf (.leaf 329030499)) (.leaf (.split (.leaf 335479948) (.leaf 526585703))))) (.split (.leaf (.leaf 494653056)) (.leaf (.split (.leaf 375339935) (.leaf 522540518))))))

theorem h18_4_4 : Box.replay (testDisk 30) 18 4 14 p18_4_4 b18_4_4 = true := by decide +kernel

def b18_4_5 : Box := (b18_4_2.contract 18 4).bisect.2


def p18_4_5 : Plan := (.split (.split (.split (.leaf (.leaf 202203788)) (.leaf (.leaf 257358114))) (.leaf (.leaf 190817920))) (.leaf (.split (.leaf 315465048) (.leaf 506877955))))

theorem h18_4_5 : Box.replay (testDisk 30) 18 4 14 p18_4_5 b18_4_5 = true := by decide +kernel


def p18_4_2 : Plan := .split p18_4_4 p18_4_5

theorem h18_4_2 : Box.replay (testDisk 30) 18 4 14 p18_4_2 b18_4_2 = true := by
  unfold p18_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_4, h18_4_5⟩

def b18_4_3 : Box := (b18_4_1.contract 18 4).bisect.2

def b18_4_6 : Box := (b18_4_3.contract 18 4).bisect.1

def b18_4_12 : Box := (b18_4_6.contract 18 4).bisect.1

def b18_4_24 : Box := (b18_4_12.contract 18 4).bisect.1

def b18_4_48 : Box := (b18_4_24.contract 18 4).bisect.1

def b18_4_96 : Box := (b18_4_48.contract 18 4).bisect.1

def b18_4_192 : Box := (b18_4_96.contract 18 4).bisect.1


def p18_4_192 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 360657410) (.leaf 425139979)) (.leaf 478801211)) (.leaf 516667114)) (.split (.leaf 561682884) (.leaf 602276048)))) (.leaf (.leaf 481579568))) (.split (.split (.leaf (.split (.split (.split (.leaf 389199544) (.leaf 501620731)) (.leaf 530544082)) (.split (.leaf 581353578) (.leaf 627194528)))) (.leaf (.split (.split (.leaf 359162762) (.leaf 524931000)) (.leaf 576416784)))) (.leaf (.split (.leaf 434493174) (.leaf 589417284)))))

theorem h18_4_192 : Box.replay (testDisk 30) 18 4 14 p18_4_192 b18_4_192 = true := by decide +kernel

def b18_4_193 : Box := (b18_4_96.contract 18 4).bisect.2


def p18_4_193 : Plan := (.split (.leaf (.split (.split (.split (.leaf 313508568) (.leaf 443109690)) (.leaf 508515488)) (.leaf 553788368))) (.leaf (.split (.split (.leaf 309205080) (.leaf 515546042)) (.leaf 566838286))))

theorem h18_4_193 : Box.replay (testDisk 30) 18 4 14 p18_4_193 b18_4_193 = true := by decide +kernel


def p18_4_96 : Plan := .split p18_4_192 p18_4_193

theorem h18_4_96 : Box.replay (testDisk 30) 18 4 14 p18_4_96 b18_4_96 = true := by
  unfold p18_4_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_192, h18_4_193⟩

def b18_4_97 : Box := (b18_4_48.contract 18 4).bisect.2


def p18_4_97 : Plan := (.leaf (.split (.split (.split (.leaf 376786832) (.leaf 489687880)) (.leaf 523180614)) (.split (.leaf 570166288) (.leaf 612094129))))

theorem h18_4_97 : Box.replay (testDisk 30) 18 4 14 p18_4_97 b18_4_97 = true := by decide +kernel


def p18_4_48 : Plan := .split p18_4_96 p18_4_97

theorem h18_4_48 : Box.replay (testDisk 30) 18 4 14 p18_4_48 b18_4_48 = true := by
  unfold p18_4_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_96, h18_4_97⟩

def b18_4_49 : Box := (b18_4_24.contract 18 4).bisect.2

def b18_4_98 : Box := (b18_4_49.contract 18 4).bisect.1


def p18_4_98 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 329563619) (.leaf 417955916)) (.leaf 487167037)) (.leaf 527009190)) (.split (.leaf 584467178) (.leaf 634155229)))) (.leaf (.split (.split (.leaf 385632320) (.leaf 535601068)) (.leaf 590637783)))) (.leaf (.split (.split (.split (.split (.leaf 321886119) (.leaf 421925068)) (.leaf 497771574)) (.leaf 534674726)) (.leaf 597646398)))) (.leaf (.split (.split (.split (.leaf 291722113) (.leaf 468718436)) (.leaf 524286968)) (.leaf 584251227))))

theorem h18_4_98 : Box.replay (testDisk 30) 18 4 14 p18_4_98 b18_4_98 = true := by decide +kernel

def b18_4_99 : Box := (b18_4_49.contract 18 4).bisect.2


def p18_4_99 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 358949728) (.leaf 440178806)) (.leaf 500907474)) (.leaf 533349000)) (.split (.leaf 591439584) (.leaf 640617684)))) (.leaf (.split (.split (.split (.leaf 305378464) (.leaf 465481959)) (.leaf 522603116)) (.leaf 579983007))))

theorem h18_4_99 : Box.replay (testDisk 30) 18 4 14 p18_4_99 b18_4_99 = true := by decide +kernel


def p18_4_49 : Plan := .split p18_4_98 p18_4_99

theorem h18_4_49 : Box.replay (testDisk 30) 18 4 14 p18_4_49 b18_4_49 = true := by
  unfold p18_4_49
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_98, h18_4_99⟩


def p18_4_24 : Plan := .split p18_4_48 p18_4_49

theorem h18_4_24 : Box.replay (testDisk 30) 18 4 14 p18_4_24 b18_4_24 = true := by
  unfold p18_4_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_48, h18_4_49⟩

def b18_4_25 : Box := (b18_4_12.contract 18 4).bisect.2


def p18_4_25 : Plan := (.split (.split (.leaf (.split (.leaf 313615680) (.leaf 554157380))) (.leaf (.leaf 542456161))) (.split (.leaf (.split (.leaf 317439853) (.leaf 551477635))) (.leaf (.leaf 482182384))))

theorem h18_4_25 : Box.replay (testDisk 30) 18 4 14 p18_4_25 b18_4_25 = true := by decide +kernel


def p18_4_12 : Plan := .split p18_4_24 p18_4_25

theorem h18_4_12 : Box.replay (testDisk 30) 18 4 14 p18_4_12 b18_4_12 = true := by
  unfold p18_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_24, h18_4_25⟩

def b18_4_13 : Box := (b18_4_6.contract 18 4).bisect.2


def p18_4_13 : Plan := (.split (.split (.leaf (.split (.split (.leaf 369248105) (.leaf 516068368)) (.leaf 559340819))) (.split (.leaf (.split (.split (.split (.leaf 327039460) (.leaf 465680164)) (.leaf 519788992)) (.leaf 572015408))) (.leaf (.split (.leaf 340977300) (.leaf 564986434))))) (.split (.leaf (.split (.leaf 240599426) (.leaf 534248798))) (.leaf (.leaf 422344608))))

theorem h18_4_13 : Box.replay (testDisk 30) 18 4 14 p18_4_13 b18_4_13 = true := by decide +kernel


def p18_4_6 : Plan := .split p18_4_12 p18_4_13

theorem h18_4_6 : Box.replay (testDisk 30) 18 4 14 p18_4_6 b18_4_6 = true := by
  unfold p18_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_12, h18_4_13⟩

def b18_4_7 : Box := (b18_4_3.contract 18 4).bisect.2


def p18_4_7 : Plan := (.split (.split (.leaf (.leaf 539719296)) (.leaf (.split (.split (.split (.leaf 324118461) (.leaf 501382700)) (.leaf 540348970)) (.leaf 607173786)))) (.split (.leaf (.split (.split (.split (.leaf 294848993) (.leaf 469810448)) (.leaf 526512937)) (.leaf 587523955))) (.leaf (.split (.leaf 445743385) (.leaf 644059684)))))

theorem h18_4_7 : Box.replay (testDisk 30) 18 4 14 p18_4_7 b18_4_7 = true := by decide +kernel


def p18_4_3 : Plan := .split p18_4_6 p18_4_7

theorem h18_4_3 : Box.replay (testDisk 30) 18 4 14 p18_4_3 b18_4_3 = true := by
  unfold p18_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_6, h18_4_7⟩


def p18_4_1 : Plan := .split p18_4_2 p18_4_3

theorem h18_4_1 : Box.replay (testDisk 30) 18 4 14 p18_4_1 b18_4_1 = true := by
  unfold p18_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_4_2, h18_4_3⟩


theorem ok18_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 18 4 (18-4) plan = true :=
  ⟨p18_4_1, h18_4_1⟩
def b18_5_1 : Box := Box.initial 18 5

def b18_5_2 : Box := (b18_5_1.contract 18 5).bisect.1

def b18_5_4 : Box := (b18_5_2.contract 18 5).bisect.1

def b18_5_8 : Box := (b18_5_4.contract 18 5).bisect.1


def p18_5_8 : Plan := (.split (.leaf (.split (.leaf 223172552) (.leaf 379399968))) (.split (.leaf (.leaf 149716896)) (.leaf (.leaf 154233192))))

theorem h18_5_8 : Box.replay (testDisk 30) 18 5 13 p18_5_8 b18_5_8 = true := by decide +kernel

def b18_5_9 : Box := (b18_5_4.contract 18 5).bisect.2

def b18_5_18 : Box := (b18_5_9.contract 18 5).bisect.1

def b18_5_36 : Box := (b18_5_18.contract 18 5).bisect.1


def p18_5_36 : Plan := (.split (.split (.split (.leaf (.leaf 340627914)) (.split (.leaf (.split (.split (.leaf 376004916) (.leaf 470619738)) (.leaf 493526559))) (.leaf (.leaf 372988054)))) (.leaf (.leaf 399180518))) (.leaf (.split (.split (.leaf 304411300) (.leaf 411657195)) (.leaf 482001091))))

theorem h18_5_36 : Box.replay (testDisk 30) 18 5 13 p18_5_36 b18_5_36 = true := by decide +kernel

def b18_5_37 : Box := (b18_5_18.contract 18 5).bisect.2


def p18_5_37 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 384415347) (.leaf 413546784)) (.leaf 441208614)) (.leaf 481061240)) (.leaf 500283678))) (.leaf (.split (.split (.leaf 424935207) (.leaf 491131049)) (.leaf 512631348)))) (.split (.leaf (.split (.leaf 391742019) (.leaf 499952564))) (.leaf (.split (.leaf 410888392) (.leaf 508756656)))))

theorem h18_5_37 : Box.replay (testDisk 30) 18 5 13 p18_5_37 b18_5_37 = true := by decide +kernel


def p18_5_18 : Plan := .split p18_5_36 p18_5_37

theorem h18_5_18 : Box.replay (testDisk 30) 18 5 13 p18_5_18 b18_5_18 = true := by
  unfold p18_5_18
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_36, h18_5_37⟩

def b18_5_19 : Box := (b18_5_9.contract 18 5).bisect.2


def p18_5_19 : Plan := (.split (.split (.leaf (.leaf 377045238)) (.split (.split (.leaf (.split (.split (.leaf 411851572) (.leaf 487578399)) (.leaf 507067977))) (.leaf (.leaf 367807827))) (.leaf (.split (.leaf 364564752) (.leaf 497362432))))) (.split (.leaf (.leaf 290051349)) (.leaf (.leaf 341381662))))

theorem h18_5_19 : Box.replay (testDisk 30) 18 5 13 p18_5_19 b18_5_19 = true := by decide +kernel


def p18_5_9 : Plan := .split p18_5_18 p18_5_19

theorem h18_5_9 : Box.replay (testDisk 30) 18 5 13 p18_5_9 b18_5_9 = true := by
  unfold p18_5_9
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_18, h18_5_19⟩


def p18_5_4 : Plan := .split p18_5_8 p18_5_9

theorem h18_5_4 : Box.replay (testDisk 30) 18 5 13 p18_5_4 b18_5_4 = true := by
  unfold p18_5_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_8, h18_5_9⟩

def b18_5_5 : Box := (b18_5_2.contract 18 5).bisect.2


def p18_5_5 : Plan := (.split (.split (.leaf (.leaf 283945391)) (.split (.split (.leaf (.split (.leaf 367188743) (.leaf 496660048))) (.split (.leaf (.leaf 257604376)) (.leaf (.leaf 297565776)))) (.split (.leaf (.leaf 390854828)) (.leaf (.split (.leaf 247355988) (.leaf 454825504)))))) (.split (.split (.leaf (.leaf 114689337)) (.leaf (.split (.split (.split (.leaf 63916121) (.leaf 103602240)) (.leaf 141951666)) (.leaf 207600890)))) (.split (.leaf (.leaf 254905332)) (.leaf (.leaf 175216359)))))

theorem h18_5_5 : Box.replay (testDisk 30) 18 5 13 p18_5_5 b18_5_5 = true := by decide +kernel


def p18_5_2 : Plan := .split p18_5_4 p18_5_5

theorem h18_5_2 : Box.replay (testDisk 30) 18 5 13 p18_5_2 b18_5_2 = true := by
  unfold p18_5_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_4, h18_5_5⟩

def b18_5_3 : Box := (b18_5_1.contract 18 5).bisect.2

def b18_5_6 : Box := (b18_5_3.contract 18 5).bisect.1


def p18_5_6 : Plan := (.split (.split (.leaf (.split (.leaf 434150185) (.leaf 518360193))) (.split (.leaf (.leaf 421809560)) (.leaf (.leaf 442435408)))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 391241132) (.leaf 427782476)) (.leaf 459469392)) (.leaf 488554092)) (.leaf 511709290))) (.leaf (.leaf 368581524))) (.split (.leaf (.leaf 488516192)) (.split (.leaf (.leaf 428223177)) (.leaf (.leaf 488805538))))))

theorem h18_5_6 : Box.replay (testDisk 30) 18 5 13 p18_5_6 b18_5_6 = true := by decide +kernel

def b18_5_7 : Box := (b18_5_3.contract 18 5).bisect.2

def b18_5_14 : Box := (b18_5_7.contract 18 5).bisect.1


def p18_5_14 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 341677632) (.leaf 471209735)) (.leaf 501060045))) (.split (.split (.split (.leaf (.leaf 418352168)) (.leaf (.split (.leaf 327390644) (.leaf 518272881)))) (.leaf (.split (.split (.leaf 304417116) (.leaf 482106262)) (.leaf 511044992)))) (.leaf (.split (.leaf 305668056) (.leaf 509995814))))) (.split (.leaf (.leaf 362394525)) (.split (.leaf (.split (.leaf 335873500) (.leaf 512771668))) (.leaf (.leaf 304547500))))) (.split (.leaf (.leaf 340715952)) (.leaf (.split (.split (.leaf 260288980) (.leaf 425441408)) (.leaf 494087166)))))

theorem h18_5_14 : Box.replay (testDisk 30) 18 5 13 p18_5_14 b18_5_14 = true := by decide +kernel

def b18_5_15 : Box := (b18_5_7.contract 18 5).bisect.2

def b18_5_30 : Box := (b18_5_15.contract 18 5).bisect.1


def p18_5_30 : Plan := (.split (.leaf (.leaf 489212635)) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 215450212) (.leaf 294387864)) (.leaf 365460052)) (.leaf 471303844)) (.leaf 515979968))) (.leaf (.leaf 513557112))) (.leaf (.leaf 489235928))))

theorem h18_5_30 : Box.replay (testDisk 30) 18 5 13 p18_5_30 b18_5_30 = true := by decide +kernel

def b18_5_31 : Box := (b18_5_15.contract 18 5).bisect.2

def b18_5_62 : Box := (b18_5_31.contract 18 5).bisect.1

def b18_5_124 : Box := (b18_5_62.contract 18 5).bisect.1


def p18_5_124 : Plan := (.split (.split (.leaf (.split (.split (.leaf 231049287) (.leaf 467417345)) (.leaf 512701122))) (.split (.split (.leaf (.leaf 392764728)) (.split (.leaf (.split (.leaf 221202150) (.leaf 517251021))) (.leaf (.leaf 469415682)))) (.leaf (.leaf 514261719)))) (.split (.leaf (.split (.leaf 242081745) (.leaf 510067205))) (.split (.split (.split (.leaf (.split (.leaf 229187660) (.leaf 515905478))) (.leaf (.split (.leaf 230928750) (.leaf 524072728)))) (.split (.leaf (.leaf 239812446)) (.leaf (.split (.split (.leaf 178942712) (.leaf 456707388)) (.leaf 514868346))))) (.leaf (.leaf 292279046)))))

theorem h18_5_124 : Box.replay (testDisk 30) 18 5 13 p18_5_124 b18_5_124 = true := by decide +kernel

def b18_5_125 : Box := (b18_5_62.contract 18 5).bisect.2


def p18_5_125 : Plan := (.split (.leaf (.leaf 535245928)) (.leaf (.split (.leaf 229173407) (.leaf 519340515))))

theorem h18_5_125 : Box.replay (testDisk 30) 18 5 13 p18_5_125 b18_5_125 = true := by decide +kernel


def p18_5_62 : Plan := .split p18_5_124 p18_5_125

theorem h18_5_62 : Box.replay (testDisk 30) 18 5 13 p18_5_62 b18_5_62 = true := by
  unfold p18_5_62
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_124, h18_5_125⟩

def b18_5_63 : Box := (b18_5_31.contract 18 5).bisect.2


def p18_5_63 : Plan := (.split (.leaf (.leaf 498911039)) (.split (.split (.split (.leaf (.leaf 442046944)) (.leaf (.split (.split (.leaf 191753918) (.leaf 487231312)) (.leaf 531257062)))) (.leaf (.leaf 516330396))) (.leaf (.leaf 514418602))))

theorem h18_5_63 : Box.replay (testDisk 30) 18 5 13 p18_5_63 b18_5_63 = true := by decide +kernel


def p18_5_31 : Plan := .split p18_5_62 p18_5_63

theorem h18_5_31 : Box.replay (testDisk 30) 18 5 13 p18_5_31 b18_5_31 = true := by
  unfold p18_5_31
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_62, h18_5_63⟩


def p18_5_15 : Plan := .split p18_5_30 p18_5_31

theorem h18_5_15 : Box.replay (testDisk 30) 18 5 13 p18_5_15 b18_5_15 = true := by
  unfold p18_5_15
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_30, h18_5_31⟩


def p18_5_7 : Plan := .split p18_5_14 p18_5_15

theorem h18_5_7 : Box.replay (testDisk 30) 18 5 13 p18_5_7 b18_5_7 = true := by
  unfold p18_5_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_14, h18_5_15⟩


def p18_5_3 : Plan := .split p18_5_6 p18_5_7

theorem h18_5_3 : Box.replay (testDisk 30) 18 5 13 p18_5_3 b18_5_3 = true := by
  unfold p18_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_6, h18_5_7⟩


def p18_5_1 : Plan := .split p18_5_2 p18_5_3

theorem h18_5_1 : Box.replay (testDisk 30) 18 5 13 p18_5_1 b18_5_1 = true := by
  unfold p18_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h18_5_2, h18_5_3⟩


theorem ok18_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 18 5 (18-5) plan = true :=
  ⟨p18_5_1, h18_5_1⟩

end Borcea.Far.Replay
