import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b11_2_1 : Box := Box.initial 11 2

def b11_2_2 : Box := (b11_2_1.contract 11 2).bisect.1


def p11_2_2 : Plan := (.split (.leaf (.split (.split (.leaf 341547015) (.leaf 424413588)) (.leaf 489266609))) (.split (.split (.split (.split (.split (.leaf (.leaf 479371652)) (.leaf (.split (.leaf 449139304) (.leaf 659819979)))) (.split (.leaf (.leaf 480421556)) (.leaf (.leaf 464510359)))) (.leaf (.leaf 489908228))) (.split (.leaf (.split (.split (.split (.leaf 456509092) (.leaf 561645596)) (.leaf 628966855)) (.split (.leaf 712703218) (.split (.leaf 775868712) (.leaf 803516420))))) (.leaf (.split (.split (.leaf 489356716) (.leaf 650706411)) (.leaf 736096019))))) (.split (.leaf (.leaf 448242582)) (.leaf (.leaf 569381392)))))

theorem h11_2_2 : Box.replay (testDisk 30) 11 2 9 p11_2_2 b11_2_2 = true := by decide +kernel

def b11_2_3 : Box := (b11_2_1.contract 11 2).bisect.2


def p11_2_3 : Plan := (.split (.split (.leaf (.leaf 279137532)) (.leaf (.split (.split (.split (.leaf 142193498) (.leaf 175196866)) (.leaf 207420001)) (.leaf 264022123)))) (.split (.split (.leaf (.leaf 408819653)) (.leaf (.leaf 641738327))) (.leaf (.leaf 608438770))))

theorem h11_2_3 : Box.replay (testDisk 30) 11 2 9 p11_2_3 b11_2_3 = true := by decide +kernel


def p11_2_1 : Plan := .split p11_2_2 p11_2_3

theorem h11_2_1 : Box.replay (testDisk 30) 11 2 9 p11_2_1 b11_2_1 = true := by
  unfold p11_2_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_2_2, h11_2_3⟩


theorem ok11_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 11 2 (11-2) plan = true :=
  ⟨p11_2_1, h11_2_1⟩
def b11_3_1 : Box := Box.initial 11 3

def b11_3_2 : Box := (b11_3_1.contract 11 3).bisect.1

def b11_3_4 : Box := (b11_3_2.contract 11 3).bisect.1

def b11_3_8 : Box := (b11_3_4.contract 11 3).bisect.1

def b11_3_16 : Box := (b11_3_8.contract 11 3).bisect.1


def p11_3_16 : Plan := (.split (.leaf (.leaf 265433640)) (.split (.split (.split (.leaf (.leaf 314865225)) (.split (.split (.leaf (.split (.split (.leaf 378023046) (.leaf 471613710)) (.leaf 518519640))) (.leaf (.split (.leaf 372787948) (.leaf 518745093)))) (.leaf (.leaf 431111399)))) (.split (.leaf (.leaf 297493374)) (.leaf (.split (.leaf 337760796) (.leaf 509553410))))) (.leaf (.split (.leaf 364269077) (.leaf 524183688)))))

theorem h11_3_16 : Box.replay (testDisk 30) 11 3 8 p11_3_16 b11_3_16 = true := by decide +kernel

def b11_3_17 : Box := (b11_3_8.contract 11 3).bisect.2


def p11_3_17 : Plan := (.split (.split (.split (.leaf (.leaf 181559753)) (.leaf (.leaf 163224710))) (.leaf (.leaf 294950924))) (.split (.split (.split (.leaf (.leaf 300007088)) (.leaf (.leaf 456146088))) (.leaf (.leaf 430105030))) (.leaf (.split (.split (.leaf 279087916) (.leaf 387073760)) (.leaf 465031056)))))

theorem h11_3_17 : Box.replay (testDisk 30) 11 3 8 p11_3_17 b11_3_17 = true := by decide +kernel


def p11_3_8 : Plan := .split p11_3_16 p11_3_17

theorem h11_3_8 : Box.replay (testDisk 30) 11 3 8 p11_3_8 b11_3_8 = true := by
  unfold p11_3_8
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_16, h11_3_17⟩

def b11_3_9 : Box := (b11_3_4.contract 11 3).bisect.2


def p11_3_9 : Plan := (.split (.leaf (.split (.split (.leaf 375311504) (.leaf 461879228)) (.leaf 524240702))) (.split (.leaf (.leaf 307813240)) (.leaf (.split (.split (.split (.split (.leaf 231393448) (.leaf 263102003)) (.leaf 291263876)) (.leaf 342421776)) (.leaf 425666431)))))

theorem h11_3_9 : Box.replay (testDisk 30) 11 3 8 p11_3_9 b11_3_9 = true := by decide +kernel


def p11_3_4 : Plan := .split p11_3_8 p11_3_9

theorem h11_3_4 : Box.replay (testDisk 30) 11 3 8 p11_3_4 b11_3_4 = true := by
  unfold p11_3_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_8, h11_3_9⟩

def b11_3_5 : Box := (b11_3_2.contract 11 3).bisect.2

def b11_3_10 : Box := (b11_3_5.contract 11 3).bisect.1

def b11_3_20 : Box := (b11_3_10.contract 11 3).bisect.1


def p11_3_20 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.leaf 413131548) (.leaf 544056302))) (.leaf (.split (.leaf 440880248) (.leaf 563461022)))) (.leaf (.split (.split (.leaf 410806532) (.leaf 513445180)) (.leaf 551824064)))) (.leaf (.split (.split (.leaf 417347215) (.leaf 517637434)) (.leaf 558261816)))) (.split (.leaf (.leaf 547303497)) (.leaf (.split (.split (.leaf 450562224) (.leaf 547097678)) (.leaf 597427744))))) (.leaf (.leaf 480305710)))

theorem h11_3_20 : Box.replay (testDisk 30) 11 3 8 p11_3_20 b11_3_20 = true := by decide +kernel

def b11_3_21 : Box := (b11_3_10.contract 11 3).bisect.2


def p11_3_21 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 393456920) (.leaf 425913436)) (.leaf 456008205)) (.leaf 504832896)) (.split (.leaf 555615400) (.leaf 589026400)))) (.leaf (.split (.split (.leaf 382769272) (.leaf 495422496)) (.leaf 552490439)))) (.split (.leaf (.split (.leaf 480539312) (.leaf 618171891))) (.split (.split (.leaf (.leaf 435115968)) (.leaf (.leaf 565468367))) (.leaf (.leaf 599111684))))) (.leaf (.split (.leaf 383225328) (.leaf 547354896))))

theorem h11_3_21 : Box.replay (testDisk 30) 11 3 8 p11_3_21 b11_3_21 = true := by decide +kernel


def p11_3_10 : Plan := .split p11_3_20 p11_3_21

theorem h11_3_10 : Box.replay (testDisk 30) 11 3 8 p11_3_10 b11_3_10 = true := by
  unfold p11_3_10
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_20, h11_3_21⟩

def b11_3_11 : Box := (b11_3_5.contract 11 3).bisect.2

def b11_3_22 : Box := (b11_3_11.contract 11 3).bisect.1

def b11_3_44 : Box := (b11_3_22.contract 11 3).bisect.1


def p11_3_44 : Plan := (.split (.split (.split (.leaf (.leaf 415201792)) (.leaf (.split (.leaf 365047768) (.leaf 562726320)))) (.split (.leaf (.leaf 374806210)) (.leaf (.leaf 525233221)))) (.split (.leaf (.split (.split (.split (.leaf 376791110) (.leaf 446138911)) (.leaf 499488844)) (.leaf 560958972))) (.leaf (.split (.split (.split (.leaf 322542182) (.leaf 396633940)) (.leaf 455931988)) (.leaf 539234434)))))

theorem h11_3_44 : Box.replay (testDisk 30) 11 3 8 p11_3_44 b11_3_44 = true := by decide +kernel

def b11_3_45 : Box := (b11_3_22.contract 11 3).bisect.2


def p11_3_45 : Plan := (.split (.leaf (.split (.split (.split (.leaf 310748706) (.leaf 456013872)) (.leaf 533633708)) (.leaf 603274368))) (.split (.split (.leaf (.split (.split (.leaf 273500403) (.leaf 483928392)) (.leaf 568548300))) (.leaf (.leaf 541413926))) (.leaf (.leaf 578608136))))

theorem h11_3_45 : Box.replay (testDisk 30) 11 3 8 p11_3_45 b11_3_45 = true := by decide +kernel


def p11_3_22 : Plan := .split p11_3_44 p11_3_45

theorem h11_3_22 : Box.replay (testDisk 30) 11 3 8 p11_3_22 b11_3_22 = true := by
  unfold p11_3_22
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_44, h11_3_45⟩

def b11_3_23 : Box := (b11_3_11.contract 11 3).bisect.2


def p11_3_23 : Plan := (.split (.leaf (.leaf 498054140)) (.leaf (.split (.leaf 313265184) (.leaf 530571104))))

theorem h11_3_23 : Box.replay (testDisk 30) 11 3 8 p11_3_23 b11_3_23 = true := by decide +kernel


def p11_3_11 : Plan := .split p11_3_22 p11_3_23

theorem h11_3_11 : Box.replay (testDisk 30) 11 3 8 p11_3_11 b11_3_11 = true := by
  unfold p11_3_11
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_22, h11_3_23⟩


def p11_3_5 : Plan := .split p11_3_10 p11_3_11

theorem h11_3_5 : Box.replay (testDisk 30) 11 3 8 p11_3_5 b11_3_5 = true := by
  unfold p11_3_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_10, h11_3_11⟩


def p11_3_2 : Plan := .split p11_3_4 p11_3_5

theorem h11_3_2 : Box.replay (testDisk 30) 11 3 8 p11_3_2 b11_3_2 = true := by
  unfold p11_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_4, h11_3_5⟩

def b11_3_3 : Box := (b11_3_1.contract 11 3).bisect.2


def p11_3_3 : Plan := (.split (.split (.leaf (.leaf 153485489)) (.leaf (.split (.leaf 162990274) (.leaf 318201530)))) (.split (.split (.leaf (.leaf 145533996)) (.leaf (.leaf 222194976))) (.leaf (.leaf 122773083))))

theorem h11_3_3 : Box.replay (testDisk 30) 11 3 8 p11_3_3 b11_3_3 = true := by decide +kernel


def p11_3_1 : Plan := .split p11_3_2 p11_3_3

theorem h11_3_1 : Box.replay (testDisk 30) 11 3 8 p11_3_1 b11_3_1 = true := by
  unfold p11_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_3_2, h11_3_3⟩


theorem ok11_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 11 3 (11-3) plan = true :=
  ⟨p11_3_1, h11_3_1⟩
def b11_4_1 : Box := Box.initial 11 4

def b11_4_2 : Box := (b11_4_1.contract 11 4).bisect.1


def p11_4_2 : Plan := (.split (.split (.leaf (.leaf 131821625)) (.leaf (.leaf 43232058))) (.split (.split (.split (.leaf (.leaf 38836086)) (.leaf (.leaf 31798024))) (.split (.leaf (.leaf 296455014)) (.leaf (.leaf 20104448)))) (.split (.leaf (.leaf 318191724)) (.split (.leaf (.leaf 76308064)) (.leaf (.leaf 384397063))))))

theorem h11_4_2 : Box.replay (testDisk 30) 11 4 7 p11_4_2 b11_4_2 = true := by decide +kernel

def b11_4_3 : Box := (b11_4_1.contract 11 4).bisect.2

def b11_4_6 : Box := (b11_4_3.contract 11 4).bisect.1

def b11_4_12 : Box := (b11_4_6.contract 11 4).bisect.1

def b11_4_24 : Box := (b11_4_12.contract 11 4).bisect.1


def p11_4_24 : Plan := (.split (.split (.leaf (.leaf 47043964)) (.split (.split (.leaf (.leaf 32207277)) (.leaf (.leaf 68908958))) (.split (.leaf (.leaf 21696860)) (.leaf (.leaf 31272777))))) (.split (.split (.split (.leaf (.leaf 64412310)) (.leaf (.leaf 96207739))) (.split (.leaf (.leaf 50122768)) (.leaf (.leaf 63500117)))) (.leaf (.leaf 146676396))))

theorem h11_4_24 : Box.replay (testDisk 30) 11 4 7 p11_4_24 b11_4_24 = true := by decide +kernel

def b11_4_25 : Box := (b11_4_12.contract 11 4).bisect.2

def b11_4_50 : Box := (b11_4_25.contract 11 4).bisect.1


def p11_4_50 : Plan := (.split (.leaf (.leaf 73742782)) (.split (.split (.leaf (.leaf 18320660)) (.leaf (.leaf 19644924))) (.split (.leaf (.leaf 30552381)) (.split (.leaf (.leaf 44719342)) (.split (.leaf (.leaf 15270160)) (.leaf (.leaf 12561460)))))))

theorem h11_4_50 : Box.replay (testDisk 30) 11 4 7 p11_4_50 b11_4_50 = true := by decide +kernel

def b11_4_51 : Box := (b11_4_25.contract 11 4).bisect.2


def p11_4_51 : Plan := (.split (.split (.split (.leaf (.leaf 46815784)) (.leaf (.split (.leaf 48128851) (.leaf 198875232)))) (.split (.leaf (.leaf 58722170)) (.split (.leaf (.leaf 76541644)) (.split (.leaf (.leaf 47874752)) (.leaf (.leaf 41147444)))))) (.split (.split (.leaf (.leaf 29269088)) (.leaf (.leaf 271075936))) (.split (.split (.split (.leaf (.leaf 33737844)) (.leaf (.leaf 26936172))) (.split (.leaf (.leaf 150563909)) (.leaf (.leaf 22262677)))) (.split (.split (.leaf (.leaf 163259805)) (.leaf (.leaf 36536838))) (.leaf (.leaf 361452932))))))

theorem h11_4_51 : Box.replay (testDisk 30) 11 4 7 p11_4_51 b11_4_51 = true := by decide +kernel


def p11_4_25 : Plan := .split p11_4_50 p11_4_51

theorem h11_4_25 : Box.replay (testDisk 30) 11 4 7 p11_4_25 b11_4_25 = true := by
  unfold p11_4_25
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_50, h11_4_51⟩


def p11_4_12 : Plan := .split p11_4_24 p11_4_25

theorem h11_4_12 : Box.replay (testDisk 30) 11 4 7 p11_4_12 b11_4_12 = true := by
  unfold p11_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_24, h11_4_25⟩

def b11_4_13 : Box := (b11_4_6.contract 11 4).bisect.2


def p11_4_13 : Plan := (.split (.leaf (.leaf 124483334)) (.split (.split (.split (.split (.split (.split (.leaf (.leaf 13563730)) (.leaf (.leaf 7644976))) (.leaf (.leaf 267888288))) (.leaf (.leaf 252633920))) (.split (.split (.split (.split (.leaf (.leaf 11071980)) (.leaf (.leaf 17541324))) (.split (.leaf (.leaf 8370560)) (.leaf (.leaf 10661504)))) (.split (.leaf (.leaf 120870181)) (.split (.split (.leaf (.leaf 1288059)) (.leaf (.leaf 197145849))) (.leaf (.leaf 185718248))))) (.split (.split (.leaf (.leaf 137700736)) (.split (.leaf (.leaf 18090577)) (.leaf (.leaf 197945062)))) (.leaf (.leaf 341834722))))) (.leaf (.leaf 282189758))) (.leaf (.leaf 303668234))))

theorem h11_4_13 : Box.replay (testDisk 30) 11 4 7 p11_4_13 b11_4_13 = true := by decide +kernel


def p11_4_6 : Plan := .split p11_4_12 p11_4_13

theorem h11_4_6 : Box.replay (testDisk 30) 11 4 7 p11_4_6 b11_4_6 = true := by
  unfold p11_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_12, h11_4_13⟩

def b11_4_7 : Box := (b11_4_3.contract 11 4).bisect.2

def b11_4_14 : Box := (b11_4_7.contract 11 4).bisect.1


def p11_4_14 : Plan := (.leaf (.leaf 171963810))

theorem h11_4_14 : Box.replay (testDisk 30) 11 4 7 p11_4_14 b11_4_14 = true := by decide +kernel

def b11_4_15 : Box := (b11_4_7.contract 11 4).bisect.2


def p11_4_15 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 60647641) (.leaf 157602429)) (.leaf 241538328))) (.leaf (.leaf 289832780))) (.split (.split (.split (.leaf (.split (.leaf 61846920) (.leaf 237493860))) (.leaf (.split (.split (.leaf 55193192) (.leaf 150793544)) (.leaf 231076352)))) (.split (.leaf (.leaf 175788243)) (.leaf (.split (.leaf 50629433) (.leaf 227351223))))) (.split (.split (.leaf (.leaf 184590019)) (.leaf (.split (.split (.split (.leaf 64558164) (.leaf 126225068)) (.leaf 176371584)) (.leaf 268924300)))) (.leaf (.leaf 377741346))))) (.leaf (.leaf 318620228))) (.leaf (.leaf 335379075)))

theorem h11_4_15 : Box.replay (testDisk 30) 11 4 7 p11_4_15 b11_4_15 = true := by decide +kernel


def p11_4_7 : Plan := .split p11_4_14 p11_4_15

theorem h11_4_7 : Box.replay (testDisk 30) 11 4 7 p11_4_7 b11_4_7 = true := by
  unfold p11_4_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_14, h11_4_15⟩


def p11_4_3 : Plan := .split p11_4_6 p11_4_7

theorem h11_4_3 : Box.replay (testDisk 30) 11 4 7 p11_4_3 b11_4_3 = true := by
  unfold p11_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_6, h11_4_7⟩


def p11_4_1 : Plan := .split p11_4_2 p11_4_3

theorem h11_4_1 : Box.replay (testDisk 30) 11 4 7 p11_4_1 b11_4_1 = true := by
  unfold p11_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h11_4_2, h11_4_3⟩


theorem ok11_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 11 4 (11-4) plan = true :=
  ⟨p11_4_1, h11_4_1⟩

end Borcea.Far.Replay
