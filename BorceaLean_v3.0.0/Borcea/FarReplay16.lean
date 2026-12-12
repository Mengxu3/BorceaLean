import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b16_2_1 : Box := Box.initial 16 2


def p16_2_1 : Plan := (.split (.split (.leaf (.leaf 456233369)) (.split (.split (.leaf (.leaf 534334912)) (.leaf (.leaf 606854942))) (.leaf (.split (.split (.leaf 363834866) (.leaf 502830868)) (.leaf 592509905))))) (.split (.leaf (.leaf 233415768)) (.leaf (.leaf 326355786))))

theorem h16_2_1 : Box.replay (testDisk 30) 16 2 14 p16_2_1 b16_2_1 = true := by decide +kernel


theorem ok16_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 16 2 (16-2) plan = true :=
  ⟨p16_2_1, h16_2_1⟩
def b16_3_1 : Box := Box.initial 16 3

def b16_3_2 : Box := (b16_3_1.contract 16 3).bisect.1

def b16_3_4 : Box := (b16_3_2.contract 16 3).bisect.1


def p16_3_4 : Plan := (.split (.split (.leaf (.leaf 517648362)) (.leaf (.split (.leaf 380337600) (.leaf 545086784)))) (.split (.leaf (.leaf 354459289)) (.split (.split (.leaf (.split (.split (.leaf 361633474) (.leaf 464578816)) (.leaf 520187871))) (.leaf (.leaf 422398140))) (.leaf (.leaf 464543536)))))

theorem h16_3_4 : Box.replay (testDisk 30) 16 3 13 p16_3_4 b16_3_4 = true := by decide +kernel

def b16_3_5 : Box := (b16_3_2.contract 16 3).bisect.2


def p16_3_5 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.leaf 418912182) (.leaf 586541421))) (.leaf (.split (.split (.leaf 447390428) (.leaf 568245958)) (.leaf 629393112)))) (.split (.leaf (.split (.leaf 405125728) (.leaf 590302196))) (.leaf (.leaf 450985980)))) (.leaf (.split (.leaf 453205973) (.leaf 628465682)))) (.split (.leaf (.split (.split (.leaf 461248224) (.leaf 601371652)) (.split (.leaf 674988220) (.leaf 735051800)))) (.leaf (.split (.split (.leaf 462169156) (.leaf 603987348)) (.leaf 672492326))))) (.split (.leaf (.leaf 380454712)) (.leaf (.split (.leaf 366727015) (.leaf 599483750)))))

theorem h16_3_5 : Box.replay (testDisk 30) 16 3 13 p16_3_5 b16_3_5 = true := by decide +kernel


def p16_3_2 : Plan := .split p16_3_4 p16_3_5

theorem h16_3_2 : Box.replay (testDisk 30) 16 3 13 p16_3_2 b16_3_2 = true := by
  unfold p16_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_3_4, h16_3_5⟩

def b16_3_3 : Box := (b16_3_1.contract 16 3).bisect.2


def p16_3_3 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 120480320) (.leaf 155968614)) (.leaf 188461104)) (.leaf 248128794))) (.leaf (.leaf 401137650))) (.leaf (.leaf 258351629)))

theorem h16_3_3 : Box.replay (testDisk 30) 16 3 13 p16_3_3 b16_3_3 = true := by decide +kernel


def p16_3_1 : Plan := .split p16_3_2 p16_3_3

theorem h16_3_1 : Box.replay (testDisk 30) 16 3 13 p16_3_1 b16_3_1 = true := by
  unfold p16_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_3_2, h16_3_3⟩


theorem ok16_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 16 3 (16-3) plan = true :=
  ⟨p16_3_1, h16_3_1⟩
def b16_4_1 : Box := Box.initial 16 4

def b16_4_2 : Box := (b16_4_1.contract 16 4).bisect.1

def b16_4_4 : Box := (b16_4_2.contract 16 4).bisect.1

def b16_4_8 : Box := (b16_4_4.contract 16 4).bisect.1


def p16_4_8 : Plan := (.split (.leaf (.split (.split (.split (.leaf 177484101) (.leaf 220924142)) (.leaf 262382508)) (.leaf 331511724))) (.split (.split (.split (.leaf (.split (.leaf 349741870) (.leaf 496836057))) (.split (.split (.split (.leaf (.leaf 437782818)) (.leaf (.split (.leaf 456380418) (.leaf 535019304)))) (.leaf (.leaf 504229814))) (.leaf (.split (.leaf 409214064) (.leaf 522482688))))) (.leaf (.split (.leaf 461268916) (.leaf 535674256)))) (.split (.split (.leaf (.leaf 329592848)) (.leaf (.leaf 429077726))) (.leaf (.split (.split (.split (.leaf 333549716) (.leaf 392622492)) (.leaf 443936333)) (.leaf 503901322))))))

theorem h16_4_8 : Box.replay (testDisk 30) 16 4 12 p16_4_8 b16_4_8 = true := by decide +kernel

def b16_4_9 : Box := (b16_4_4.contract 16 4).bisect.2


def p16_4_9 : Plan := (.split (.leaf (.leaf 384709810)) (.leaf (.split (.split (.split (.leaf 304668774) (.leaf 367127106)) (.leaf 420520803)) (.leaf 497607912))))

theorem h16_4_9 : Box.replay (testDisk 30) 16 4 12 p16_4_9 b16_4_9 = true := by decide +kernel


def p16_4_4 : Plan := .split p16_4_8 p16_4_9

theorem h16_4_4 : Box.replay (testDisk 30) 16 4 12 p16_4_4 b16_4_4 = true := by
  unfold p16_4_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_8, h16_4_9⟩

def b16_4_5 : Box := (b16_4_2.contract 16 4).bisect.2


def p16_4_5 : Plan := (.split (.split (.leaf (.leaf 140106200)) (.leaf (.leaf 303748936))) (.split (.leaf (.leaf 132774666)) (.leaf (.leaf 262849776))))

theorem h16_4_5 : Box.replay (testDisk 30) 16 4 12 p16_4_5 b16_4_5 = true := by decide +kernel


def p16_4_2 : Plan := .split p16_4_4 p16_4_5

theorem h16_4_2 : Box.replay (testDisk 30) 16 4 12 p16_4_2 b16_4_2 = true := by
  unfold p16_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_4, h16_4_5⟩

def b16_4_3 : Box := (b16_4_1.contract 16 4).bisect.2

def b16_4_6 : Box := (b16_4_3.contract 16 4).bisect.1

def b16_4_12 : Box := (b16_4_6.contract 16 4).bisect.1

def b16_4_24 : Box := (b16_4_12.contract 16 4).bisect.1

def b16_4_48 : Box := (b16_4_24.contract 16 4).bisect.1

def b16_4_96 : Box := (b16_4_48.contract 16 4).bisect.1


def p16_4_96 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 375280707) (.leaf 424287556)) (.leaf 467261996)) (.leaf 506509356)) (.split (.leaf 543555862) (.leaf 577694637)))) (.leaf (.split (.leaf 384587753) (.leaf 542332840)))) (.leaf (.split (.leaf 412748853) (.leaf 548723622))))

theorem h16_4_96 : Box.replay (testDisk 30) 16 4 12 p16_4_96 b16_4_96 = true := by decide +kernel

def b16_4_97 : Box := (b16_4_48.contract 16 4).bisect.2

def b16_4_194 : Box := (b16_4_97.contract 16 4).bisect.1


def p16_4_194 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 299277681) (.leaf 372592621)) (.leaf 432135424)) (.leaf 502545600)) (.leaf 548454937))) (.split (.leaf (.split (.leaf 418429080) (.leaf 591105660))) (.leaf (.split (.split (.split (.leaf 271156887) (.leaf 428480368)) (.leaf 506588430)) (.leaf 559314368))))) (.leaf (.leaf 490717668)))

theorem h16_4_194 : Box.replay (testDisk 30) 16 4 12 p16_4_194 b16_4_194 = true := by decide +kernel

def b16_4_195 : Box := (b16_4_97.contract 16 4).bisect.2


def p16_4_195 : Plan := (.split (.split (.leaf (.split (.leaf 362247232) (.leaf 553674522))) (.leaf (.split (.split (.split (.split (.leaf 254682033) (.leaf 342352348)) (.leaf 411858236)) (.leaf 501817212)) (.leaf 552791448)))) (.leaf (.split (.split (.split (.split (.leaf 252057548) (.leaf 335821232)) (.leaf 404164878)) (.leaf 498811984)) (.leaf 547429719))))

theorem h16_4_195 : Box.replay (testDisk 30) 16 4 12 p16_4_195 b16_4_195 = true := by decide +kernel


def p16_4_97 : Plan := .split p16_4_194 p16_4_195

theorem h16_4_97 : Box.replay (testDisk 30) 16 4 12 p16_4_97 b16_4_97 = true := by
  unfold p16_4_97
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_194, h16_4_195⟩


def p16_4_48 : Plan := .split p16_4_96 p16_4_97

theorem h16_4_48 : Box.replay (testDisk 30) 16 4 12 p16_4_48 b16_4_48 = true := by
  unfold p16_4_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_96, h16_4_97⟩

def b16_4_49 : Box := (b16_4_24.contract 16 4).bisect.2


def p16_4_49 : Plan := (.split (.leaf (.leaf 427267184)) (.leaf (.split (.leaf 344560706) (.leaf 541604778))))

theorem h16_4_49 : Box.replay (testDisk 30) 16 4 12 p16_4_49 b16_4_49 = true := by decide +kernel


def p16_4_24 : Plan := .split p16_4_48 p16_4_49

theorem h16_4_24 : Box.replay (testDisk 30) 16 4 12 p16_4_24 b16_4_24 = true := by
  unfold p16_4_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_48, h16_4_49⟩

def b16_4_25 : Box := (b16_4_12.contract 16 4).bisect.2


def p16_4_25 : Plan := (.split (.split (.leaf (.split (.leaf 411867814) (.leaf 544059445))) (.split (.split (.split (.leaf (.leaf 388381808)) (.leaf (.split (.split (.leaf 294674732) (.leaf 504011012)) (.leaf 550996438)))) (.leaf (.split (.leaf 298518912) (.leaf 546306348)))) (.leaf (.split (.split (.split (.leaf 283320592) (.leaf 410068440)) (.leaf 497109415)) (.leaf 541667368))))) (.split (.leaf (.leaf 434866832)) (.leaf (.leaf 516324592))))

theorem h16_4_25 : Box.replay (testDisk 30) 16 4 12 p16_4_25 b16_4_25 = true := by decide +kernel


def p16_4_12 : Plan := .split p16_4_24 p16_4_25

theorem h16_4_12 : Box.replay (testDisk 30) 16 4 12 p16_4_12 b16_4_12 = true := by
  unfold p16_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_24, h16_4_25⟩

def b16_4_13 : Box := (b16_4_6.contract 16 4).bisect.2


def p16_4_13 : Plan := (.split (.split (.leaf (.leaf 519207569)) (.leaf (.split (.split (.split (.leaf 316212712) (.leaf 476837096)) (.leaf 522083168)) (.leaf 580169457)))) (.split (.split (.split (.split (.leaf (.split (.split (.leaf 262412704) (.leaf 503829864)) (.leaf 555812671))) (.leaf (.leaf 465079436))) (.split (.leaf (.split (.leaf 278251936) (.leaf 552870947))) (.leaf (.split (.leaf 276117774) (.leaf 559571544))))) (.leaf (.leaf 490530580))) (.leaf (.leaf 483140122))))

theorem h16_4_13 : Box.replay (testDisk 30) 16 4 12 p16_4_13 b16_4_13 = true := by decide +kernel


def p16_4_6 : Plan := .split p16_4_12 p16_4_13

theorem h16_4_6 : Box.replay (testDisk 30) 16 4 12 p16_4_6 b16_4_6 = true := by
  unfold p16_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_12, h16_4_13⟩

def b16_4_7 : Box := (b16_4_3.contract 16 4).bisect.2

def b16_4_14 : Box := (b16_4_7.contract 16 4).bisect.1

def b16_4_28 : Box := (b16_4_14.contract 16 4).bisect.1

def b16_4_56 : Box := (b16_4_28.contract 16 4).bisect.1


def p16_4_56 : Plan := (.split (.leaf (.split (.split (.leaf 323979094) (.leaf 489469952)) (.leaf 529373472))) (.split (.split (.split (.leaf (.split (.leaf 291627884) (.leaf 544125304))) (.leaf (.split (.split (.leaf 265525944) (.leaf 501829318)) (.leaf 552214440)))) (.split (.leaf (.leaf 333172820)) (.leaf (.split (.leaf 276818996) (.leaf 548927770))))) (.split (.leaf (.split (.split (.split (.split (.leaf 195197318) (.leaf 288356788)) (.leaf 364471858)) (.leaf 477858032)) (.leaf 540063945))) (.leaf (.split (.split (.leaf 207781412) (.leaf 473440022)) (.leaf 536868742))))))

theorem h16_4_56 : Box.replay (testDisk 30) 16 4 12 p16_4_56 b16_4_56 = true := by decide +kernel

def b16_4_57 : Box := (b16_4_28.contract 16 4).bisect.2


def p16_4_57 : Plan := (.split (.leaf (.leaf 379164864)) (.split (.leaf (.split (.split (.leaf 279582569) (.leaf 498659372)) (.leaf 544925002))) (.leaf (.split (.split (.split (.split (.leaf 189846560) (.leaf 273943462)) (.leaf 343363310)) (.leaf 451599072)) (.leaf 529403187)))))

theorem h16_4_57 : Box.replay (testDisk 30) 16 4 12 p16_4_57 b16_4_57 = true := by decide +kernel


def p16_4_28 : Plan := .split p16_4_56 p16_4_57

theorem h16_4_28 : Box.replay (testDisk 30) 16 4 12 p16_4_28 b16_4_28 = true := by
  unfold p16_4_28
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_56, h16_4_57⟩

def b16_4_29 : Box := (b16_4_14.contract 16 4).bisect.2


def p16_4_29 : Plan := (.split (.leaf (.leaf 308179481)) (.split (.leaf (.leaf 380770426)) (.leaf (.leaf 501297058))))

theorem h16_4_29 : Box.replay (testDisk 30) 16 4 12 p16_4_29 b16_4_29 = true := by decide +kernel


def p16_4_14 : Plan := .split p16_4_28 p16_4_29

theorem h16_4_14 : Box.replay (testDisk 30) 16 4 12 p16_4_14 b16_4_14 = true := by
  unfold p16_4_14
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_28, h16_4_29⟩

def b16_4_15 : Box := (b16_4_7.contract 16 4).bisect.2


def p16_4_15 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 240820710) (.leaf 417928609)) (.leaf 506142426)) (.leaf 562319776))) (.leaf (.split (.split (.leaf 254298842) (.leaf 504796133)) (.leaf 558114176)))) (.leaf (.leaf 532781250))) (.split (.split (.split (.leaf (.split (.split (.split (.leaf 229794194) (.leaf 400184112)) (.leaf 500910906)) (.leaf 555501508))) (.leaf (.split (.split (.leaf 240085853) (.leaf 499360240)) (.leaf 551848765)))) (.leaf (.leaf 482814286))) (.leaf (.leaf 484416251))))

theorem h16_4_15 : Box.replay (testDisk 30) 16 4 12 p16_4_15 b16_4_15 = true := by decide +kernel


def p16_4_7 : Plan := .split p16_4_14 p16_4_15

theorem h16_4_7 : Box.replay (testDisk 30) 16 4 12 p16_4_7 b16_4_7 = true := by
  unfold p16_4_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_14, h16_4_15⟩


def p16_4_3 : Plan := .split p16_4_6 p16_4_7

theorem h16_4_3 : Box.replay (testDisk 30) 16 4 12 p16_4_3 b16_4_3 = true := by
  unfold p16_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_6, h16_4_7⟩


def p16_4_1 : Plan := .split p16_4_2 p16_4_3

theorem h16_4_1 : Box.replay (testDisk 30) 16 4 12 p16_4_1 b16_4_1 = true := by
  unfold p16_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_4_2, h16_4_3⟩


theorem ok16_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 16 4 (16-4) plan = true :=
  ⟨p16_4_1, h16_4_1⟩
def b16_5_1 : Box := Box.initial 16 5

def b16_5_2 : Box := (b16_5_1.contract 16 5).bisect.1


def p16_5_2 : Plan := (.split (.split (.split (.split (.split (.leaf (.leaf 45818778)) (.leaf (.leaf 75405086))) (.leaf (.leaf 167889816))) (.split (.leaf (.leaf 90119486)) (.leaf (.leaf 71585926)))) (.split (.split (.leaf (.leaf 138028256)) (.leaf (.leaf 197031875))) (.split (.leaf (.leaf 168729954)) (.leaf (.leaf 131806074))))) (.split (.split (.leaf (.leaf 130531376)) (.split (.split (.leaf (.leaf 182748128)) (.leaf (.leaf 102992179))) (.split (.leaf (.leaf 202533254)) (.leaf (.leaf 99438052))))) (.split (.split (.leaf (.leaf 42159528)) (.split (.leaf (.leaf 44066384)) (.split (.leaf (.leaf 39499462)) (.leaf (.leaf 466865210))))) (.split (.leaf (.leaf 394831660)) (.leaf (.leaf 73878794))))))

theorem h16_5_2 : Box.replay (testDisk 30) 16 5 11 p16_5_2 b16_5_2 = true := by decide +kernel

def b16_5_3 : Box := (b16_5_1.contract 16 5).bisect.2


def p16_5_3 : Plan := (.split (.split (.leaf (.leaf 224851076)) (.leaf (.split (.split (.split (.split (.leaf 176125829) (.leaf 212861362)) (.leaf 248196754)) (.leaf 313908704)) (.leaf 416723316)))) (.split (.split (.split (.split (.leaf (.leaf 182736253)) (.leaf (.leaf 203526909))) (.leaf (.split (.split (.split (.leaf 155545230) (.leaf 222777633)) (.leaf 286026672)) (.leaf 387210120)))) (.split (.leaf (.leaf 429117212)) (.leaf (.split (.leaf 127090688) (.leaf 366791968))))) (.split (.leaf (.leaf 457955387)) (.leaf (.split (.split (.split (.leaf 177809898) (.leaf 265915048)) (.leaf 344093024)) (.leaf 458784766))))))

theorem h16_5_3 : Box.replay (testDisk 30) 16 5 11 p16_5_3 b16_5_3 = true := by decide +kernel


def p16_5_1 : Plan := .split p16_5_2 p16_5_3

theorem h16_5_1 : Box.replay (testDisk 30) 16 5 11 p16_5_1 b16_5_1 = true := by
  unfold p16_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h16_5_2, h16_5_3⟩


theorem ok16_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 16 5 (16-5) plan = true :=
  ⟨p16_5_1, h16_5_1⟩

end Borcea.Far.Replay
