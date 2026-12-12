import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b14_2_1 : Box := Box.initial 14 2


def p14_2_1 : Plan := (.split (.split (.leaf (.leaf 429859202)) (.split (.split (.leaf (.leaf 473254036)) (.leaf (.split (.leaf 555051532) (.leaf 741608332)))) (.split (.leaf (.leaf 413376996)) (.leaf (.leaf 578538482))))) (.split (.leaf (.leaf 201596364)) (.leaf (.split (.leaf 315289612) (.leaf 481308426)))))

theorem h14_2_1 : Box.replay (testDisk 30) 14 2 12 p14_2_1 b14_2_1 = true := by decide +kernel


theorem ok14_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 14 2 (14-2) plan = true :=
  ⟨p14_2_1, h14_2_1⟩
def b14_3_1 : Box := Box.initial 14 3

def b14_3_2 : Box := (b14_3_1.contract 14 3).bisect.1

def b14_3_4 : Box := (b14_3_2.contract 14 3).bisect.1


def p14_3_4 : Plan := (.split (.split (.leaf (.leaf 472821644)) (.split (.split (.leaf (.split (.split (.leaf 446617882) (.leaf 523388973)) (.split (.leaf 563056437) (.leaf 597952802)))) (.split (.leaf (.leaf 449598904)) (.leaf (.split (.leaf 428857886) (.leaf 547041677))))) (.leaf (.leaf 533295750)))) (.split (.leaf (.leaf 284431653)) (.split (.split (.split (.leaf (.leaf 402792767)) (.leaf (.leaf 446283189))) (.leaf (.split (.leaf 362234586) (.leaf 524172146)))) (.leaf (.leaf 413036768)))))

theorem h14_3_4 : Box.replay (testDisk 30) 14 3 11 p14_3_4 b14_3_4 = true := by decide +kernel

def b14_3_5 : Box := (b14_3_2.contract 14 3).bisect.2

def b14_3_10 : Box := (b14_3_5.contract 14 3).bisect.1

def b14_3_20 : Box := (b14_3_10.contract 14 3).bisect.1

def b14_3_40 : Box := (b14_3_20.contract 14 3).bisect.1

def b14_3_80 : Box := (b14_3_40.contract 14 3).bisect.1

def b14_3_160 : Box := (b14_3_80.contract 14 3).bisect.1


def p14_3_160 : Plan := (.split (.split (.split (.leaf (.split (.leaf 441118918) (.leaf 588554898))) (.leaf (.split (.leaf 431066639) (.leaf 605506464)))) (.leaf (.split (.split (.split (.leaf 369956976) (.leaf 473028468)) (.leaf 527657106)) (.split (.leaf 586153620) (.leaf 634351262))))) (.leaf (.leaf 480964000)))

theorem h14_3_160 : Box.replay (testDisk 30) 14 3 11 p14_3_160 b14_3_160 = true := by decide +kernel

def b14_3_161 : Box := (b14_3_80.contract 14 3).bisect.2


def p14_3_161 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 416098179) (.leaf 556651410)) (.leaf 618783360))) (.leaf (.split (.split (.leaf 415256757) (.leaf 569507460)) (.leaf 636356055)))) (.leaf (.split (.split (.split (.split (.leaf 349089733) (.leaf 425362822)) (.leaf 484351920)) (.leaf 549732064)) (.split (.leaf 617671011) (.leaf 673475933))))) (.leaf (.split (.split (.leaf 403530232) (.leaf 567940841)) (.leaf 627123694))))

theorem h14_3_161 : Box.replay (testDisk 30) 14 3 11 p14_3_161 b14_3_161 = true := by decide +kernel


def p14_3_80 : Plan := .split p14_3_160 p14_3_161

theorem h14_3_80 : Box.replay (testDisk 30) 14 3 11 p14_3_80 b14_3_80 = true := by
  unfold p14_3_80
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_160, h14_3_161⟩

def b14_3_81 : Box := (b14_3_40.contract 14 3).bisect.2


def p14_3_81 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 337767936) (.leaf 450449254)) (.leaf 524172146)) (.leaf 581475664))) (.leaf (.split (.leaf 347657143) (.leaf 584007942)))) (.leaf (.split (.leaf 384677134) (.leaf 594538165)))) (.leaf (.split (.split (.split (.split (.leaf 317385029) (.leaf 399830272)) (.leaf 463091746)) (.leaf 543384456)) (.leaf 610994022))))

theorem h14_3_81 : Box.replay (testDisk 30) 14 3 11 p14_3_81 b14_3_81 = true := by decide +kernel


def p14_3_40 : Plan := .split p14_3_80 p14_3_81

theorem h14_3_40 : Box.replay (testDisk 30) 14 3 11 p14_3_40 b14_3_40 = true := by
  unfold p14_3_40
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_80, h14_3_81⟩

def b14_3_41 : Box := (b14_3_20.contract 14 3).bisect.2


def p14_3_41 : Plan := (.split (.leaf (.split (.split (.split (.leaf 445769738) (.leaf 532318724)) (.leaf 576381089)) (.split (.leaf 630971712) (.split (.leaf 678383116) (.leaf 699644528))))) (.split (.leaf (.leaf 436407369)) (.leaf (.split (.leaf 377640108) (.leaf 609259370)))))

theorem h14_3_41 : Box.replay (testDisk 30) 14 3 11 p14_3_41 b14_3_41 = true := by decide +kernel


def p14_3_20 : Plan := .split p14_3_40 p14_3_41

theorem h14_3_20 : Box.replay (testDisk 30) 14 3 11 p14_3_20 b14_3_20 = true := by
  unfold p14_3_20
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_40, h14_3_41⟩

def b14_3_21 : Box := (b14_3_10.contract 14 3).bisect.2


def p14_3_21 : Plan := (.split (.split (.leaf (.split (.leaf 535601761) (.leaf 710269227))) (.leaf (.split (.split (.leaf 405561404) (.leaf 583837219)) (.leaf 656983495)))) (.split (.split (.leaf (.split (.leaf 413555391) (.leaf 644506720))) (.leaf (.leaf 591078529))) (.leaf (.leaf 583215778))))

theorem h14_3_21 : Box.replay (testDisk 30) 14 3 11 p14_3_21 b14_3_21 = true := by decide +kernel


def p14_3_10 : Plan := .split p14_3_20 p14_3_21

theorem h14_3_10 : Box.replay (testDisk 30) 14 3 11 p14_3_10 b14_3_10 = true := by
  unfold p14_3_10
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_20, h14_3_21⟩

def b14_3_11 : Box := (b14_3_5.contract 14 3).bisect.2


def p14_3_11 : Plan := (.split (.leaf (.split (.split (.leaf 297007367) (.leaf 507174952)) (.leaf 577591774))) (.split (.split (.leaf (.leaf 417183173)) (.leaf (.leaf 576903076))) (.leaf (.leaf 607192894))))

theorem h14_3_11 : Box.replay (testDisk 30) 14 3 11 p14_3_11 b14_3_11 = true := by decide +kernel


def p14_3_5 : Plan := .split p14_3_10 p14_3_11

theorem h14_3_5 : Box.replay (testDisk 30) 14 3 11 p14_3_5 b14_3_5 = true := by
  unfold p14_3_5
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_10, h14_3_11⟩


def p14_3_2 : Plan := .split p14_3_4 p14_3_5

theorem h14_3_2 : Box.replay (testDisk 30) 14 3 11 p14_3_2 b14_3_2 = true := by
  unfold p14_3_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_4, h14_3_5⟩

def b14_3_3 : Box := (b14_3_1.contract 14 3).bisect.2


def p14_3_3 : Plan := (.split (.split (.split (.split (.leaf (.leaf 234549638)) (.leaf (.leaf 229659162))) (.leaf (.leaf 305380367))) (.leaf (.leaf 340960315))) (.leaf (.leaf 205171928)))

theorem h14_3_3 : Box.replay (testDisk 30) 14 3 11 p14_3_3 b14_3_3 = true := by decide +kernel


def p14_3_1 : Plan := .split p14_3_2 p14_3_3

theorem h14_3_1 : Box.replay (testDisk 30) 14 3 11 p14_3_1 b14_3_1 = true := by
  unfold p14_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_3_2, h14_3_3⟩


theorem ok14_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 14 3 (14-3) plan = true :=
  ⟨p14_3_1, h14_3_1⟩
def b14_4_1 : Box := Box.initial 14 4

def b14_4_2 : Box := (b14_4_1.contract 14 4).bisect.1

def b14_4_4 : Box := (b14_4_2.contract 14 4).bisect.1

def b14_4_8 : Box := (b14_4_4.contract 14 4).bisect.1

def b14_4_16 : Box := (b14_4_8.contract 14 4).bisect.1


def p14_4_16 : Plan := (.split (.split (.leaf (.split (.split (.leaf 319888858) (.leaf 396568234)) (.leaf 456726262))) (.split (.leaf (.leaf 240425980)) (.split (.split (.leaf (.leaf 256969038)) (.leaf (.leaf 318769062))) (.leaf (.leaf 299068174))))) (.leaf (.leaf 319871712)))

theorem h14_4_16 : Box.replay (testDisk 30) 14 4 10 p14_4_16 b14_4_16 = true := by decide +kernel

def b14_4_17 : Box := (b14_4_8.contract 14 4).bisect.2

def b14_4_34 : Box := (b14_4_17.contract 14 4).bisect.1

def b14_4_68 : Box := (b14_4_34.contract 14 4).bisect.1

def b14_4_136 : Box := (b14_4_68.contract 14 4).bisect.1

def b14_4_272 : Box := (b14_4_136.contract 14 4).bisect.1

def b14_4_544 : Box := (b14_4_272.contract 14 4).bisect.1


def p14_4_544 : Plan := (.split (.split (.leaf (.split (.split (.leaf 380352647) (.leaf 461396159)) (.leaf 498690880))) (.leaf (.split (.split (.split (.split (.leaf 353011250) (.leaf 375546883)) (.leaf 397914660)) (.leaf 438145555)) (.leaf 492036920)))) (.leaf (.leaf 410383350)))

theorem h14_4_544 : Box.replay (testDisk 30) 14 4 10 p14_4_544 b14_4_544 = true := by decide +kernel

def b14_4_545 : Box := (b14_4_272.contract 14 4).bisect.2

def b14_4_1090 : Box := (b14_4_545.contract 14 4).bisect.1

def b14_4_2180 : Box := (b14_4_1090.contract 14 4).bisect.1

def b14_4_4360 : Box := (b14_4_2180.contract 14 4).bisect.1


def p14_4_4360 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 397216838) (.leaf 420633888)) (.leaf 442987226)) (.leaf 482284016)) (.leaf 506161840))) (.leaf (.split (.split (.leaf 396693513) (.leaf 482477968)) (.leaf 506063055)))) (.leaf (.split (.leaf 425615030) (.leaf 512336688))))

theorem h14_4_4360 : Box.replay (testDisk 30) 14 4 10 p14_4_4360 b14_4_4360 = true := by decide +kernel

def b14_4_4361 : Box := (b14_4_2180.contract 14 4).bisect.2


def p14_4_4361 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 409091456) (.leaf 489160156)) (.leaf 511177152))) (.leaf (.split (.split (.leaf 417705283) (.leaf 492154144)) (.leaf 514758196)))) (.leaf (.split (.split (.leaf 411573884) (.leaf 491084403)) (.leaf 513659667)))) (.leaf (.split (.split (.leaf 420000586) (.leaf 492526845)) (.leaf 514430952))))

theorem h14_4_4361 : Box.replay (testDisk 30) 14 4 10 p14_4_4361 b14_4_4361 = true := by decide +kernel


def p14_4_2180 : Plan := .split p14_4_4360 p14_4_4361

theorem h14_4_2180 : Box.replay (testDisk 30) 14 4 10 p14_4_2180 b14_4_2180 = true := by
  unfold p14_4_2180
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_4360, h14_4_4361⟩

def b14_4_2181 : Box := (b14_4_1090.contract 14 4).bisect.2


def p14_4_2181 : Plan := (.split (.leaf (.split (.leaf 392717976) (.leaf 504936128))) (.leaf (.split (.leaf 415183541) (.leaf 513707637))))

theorem h14_4_2181 : Box.replay (testDisk 30) 14 4 10 p14_4_2181 b14_4_2181 = true := by decide +kernel


def p14_4_1090 : Plan := .split p14_4_2180 p14_4_2181

theorem h14_4_1090 : Box.replay (testDisk 30) 14 4 10 p14_4_1090 b14_4_1090 = true := by
  unfold p14_4_1090
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_2180, h14_4_2181⟩

def b14_4_1091 : Box := (b14_4_545.contract 14 4).bisect.2


def p14_4_1091 : Plan := (.split (.leaf (.split (.split (.split (.leaf 424624636) (.leaf 468642233)) (.leaf 493203054)) (.split (.leaf 514810341) (.leaf 535205719)))) (.leaf (.split (.split (.leaf 395159218) (.leaf 485489396)) (.leaf 508194731))))

theorem h14_4_1091 : Box.replay (testDisk 30) 14 4 10 p14_4_1091 b14_4_1091 = true := by decide +kernel


def p14_4_545 : Plan := .split p14_4_1090 p14_4_1091

theorem h14_4_545 : Box.replay (testDisk 30) 14 4 10 p14_4_545 b14_4_545 = true := by
  unfold p14_4_545
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_1090, h14_4_1091⟩


def p14_4_272 : Plan := .split p14_4_544 p14_4_545

theorem h14_4_272 : Box.replay (testDisk 30) 14 4 10 p14_4_272 b14_4_272 = true := by
  unfold p14_4_272
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_544, h14_4_545⟩

def b14_4_273 : Box := (b14_4_136.contract 14 4).bisect.2


def p14_4_273 : Plan := (.split (.leaf (.split (.leaf 355615295) (.leaf 493741533))) (.leaf (.split (.split (.split (.split (.leaf 358511896) (.leaf 385124384)) (.leaf 408490672)) (.leaf 451667202)) (.leaf 497384662))))

theorem h14_4_273 : Box.replay (testDisk 30) 14 4 10 p14_4_273 b14_4_273 = true := by decide +kernel


def p14_4_136 : Plan := .split p14_4_272 p14_4_273

theorem h14_4_136 : Box.replay (testDisk 30) 14 4 10 p14_4_136 b14_4_136 = true := by
  unfold p14_4_136
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_272, h14_4_273⟩

def b14_4_137 : Box := (b14_4_68.contract 14 4).bisect.2


def p14_4_137 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 385100708) (.leaf 410540146)) (.leaf 432290190)) (.leaf 473334024)) (.leaf 504248157))) (.leaf (.split (.split (.split (.leaf 332711054) (.leaf 384877862)) (.leaf 431547776)) (.leaf 492504434))))

theorem h14_4_137 : Box.replay (testDisk 30) 14 4 10 p14_4_137 b14_4_137 = true := by decide +kernel


def p14_4_68 : Plan := .split p14_4_136 p14_4_137

theorem h14_4_68 : Box.replay (testDisk 30) 14 4 10 p14_4_68 b14_4_68 = true := by
  unfold p14_4_68
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_136, h14_4_137⟩

def b14_4_69 : Box := (b14_4_34.contract 14 4).bisect.2

def b14_4_138 : Box := (b14_4_69.contract 14 4).bisect.1

def b14_4_276 : Box := (b14_4_138.contract 14 4).bisect.1


def p14_4_276 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 426865684) (.leaf 473904555)) (.leaf 495850776)) (.split (.leaf 518761644) (.leaf 540561226)))) (.leaf (.split (.leaf 489514579) (.leaf 539703396)))) (.split (.leaf (.split (.split (.split (.leaf 426764931) (.leaf 475063598)) (.leaf 496332224)) (.split (.leaf 519652360) (.leaf 541380096)))) (.leaf (.split (.split (.leaf 467431968) (.leaf 508071520)) (.split (.leaf 532476892) (.leaf 556139563))))))

theorem h14_4_276 : Box.replay (testDisk 30) 14 4 10 p14_4_276 b14_4_276 = true := by decide +kernel

def b14_4_277 : Box := (b14_4_138.contract 14 4).bisect.2


def p14_4_277 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 428564978) (.leaf 518736690))) (.leaf (.split (.split (.leaf 433869216) (.leaf 498740204)) (.leaf 522777644)))) (.leaf (.split (.split (.split (.leaf 424039694) (.leaf 474429413)) (.leaf 496261068)) (.split (.leaf 519831741) (.leaf 542054224))))) (.leaf (.split (.split (.leaf 415686428) (.leaf 493988031)) (.leaf 517747014)))) (.split (.leaf (.split (.leaf 489851551) (.leaf 542682454))) (.split (.leaf (.split (.leaf 439157356) (.leaf 525763802))) (.leaf (.split (.leaf 503576284) (.leaf 557649136))))))

theorem h14_4_277 : Box.replay (testDisk 30) 14 4 10 p14_4_277 b14_4_277 = true := by decide +kernel


def p14_4_138 : Plan := .split p14_4_276 p14_4_277

theorem h14_4_138 : Box.replay (testDisk 30) 14 4 10 p14_4_138 b14_4_138 = true := by
  unfold p14_4_138
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_276, h14_4_277⟩

def b14_4_139 : Box := (b14_4_69.contract 14 4).bisect.2

def b14_4_278 : Box := (b14_4_139.contract 14 4).bisect.1


def p14_4_278 : Plan := (.split (.split (.split (.leaf (.split (.leaf 417190428) (.leaf 515203160))) (.leaf (.split (.split (.leaf 423643968) (.leaf 496195898)) (.leaf 520489305)))) (.leaf (.split (.split (.leaf 416929638) (.leaf 494328985)) (.leaf 517675536)))) (.leaf (.split (.leaf 389719251) (.leaf 511990297))))

theorem h14_4_278 : Box.replay (testDisk 30) 14 4 10 p14_4_278 b14_4_278 = true := by decide +kernel

def b14_4_279 : Box := (b14_4_139.contract 14 4).bisect.2


def p14_4_279 : Plan := (.split (.split (.leaf (.split (.split (.leaf 432068818) (.leaf 500326065)) (.leaf 525816728))) (.leaf (.split (.leaf 499817558) (.leaf 557325721)))) (.split (.leaf (.split (.split (.split (.split (.leaf 423013990) (.leaf 451393184)) (.leaf 477534313)) (.leaf 499276628)) (.split (.leaf 525741240) (.split (.leaf 551240442) (.leaf 562891705))))) (.leaf (.leaf 461841839))))

theorem h14_4_279 : Box.replay (testDisk 30) 14 4 10 p14_4_279 b14_4_279 = true := by decide +kernel


def p14_4_139 : Plan := .split p14_4_278 p14_4_279

theorem h14_4_139 : Box.replay (testDisk 30) 14 4 10 p14_4_139 b14_4_139 = true := by
  unfold p14_4_139
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_278, h14_4_279⟩


def p14_4_69 : Plan := .split p14_4_138 p14_4_139

theorem h14_4_69 : Box.replay (testDisk 30) 14 4 10 p14_4_69 b14_4_69 = true := by
  unfold p14_4_69
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_138, h14_4_139⟩


def p14_4_34 : Plan := .split p14_4_68 p14_4_69

theorem h14_4_34 : Box.replay (testDisk 30) 14 4 10 p14_4_34 b14_4_34 = true := by
  unfold p14_4_34
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_68, h14_4_69⟩

def b14_4_35 : Box := (b14_4_17.contract 14 4).bisect.2


def p14_4_35 : Plan := (.split (.split (.leaf (.leaf 390049810)) (.split (.split (.split (.leaf (.split (.leaf 424413913) (.leaf 518212808))) (.leaf (.split (.split (.split (.leaf 407519576) (.leaf 464815530)) (.leaf 495086633)) (.leaf 521101552)))) (.split (.leaf (.leaf 383589216)) (.leaf (.leaf 398711874)))) (.split (.leaf (.split (.split (.leaf 424028136) (.leaf 497690128)) (.leaf 522352492))) (.leaf (.split (.leaf 379855020) (.leaf 511622021)))))) (.split (.leaf (.split (.leaf 290925195) (.leaf 468927972))) (.leaf (.split (.split (.split (.leaf 329599404) (.leaf 396585009)) (.leaf 450913746)) (.leaf 502468782)))))

theorem h14_4_35 : Box.replay (testDisk 30) 14 4 10 p14_4_35 b14_4_35 = true := by decide +kernel


def p14_4_17 : Plan := .split p14_4_34 p14_4_35

theorem h14_4_17 : Box.replay (testDisk 30) 14 4 10 p14_4_17 b14_4_17 = true := by
  unfold p14_4_17
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_34, h14_4_35⟩


def p14_4_8 : Plan := .split p14_4_16 p14_4_17

theorem h14_4_8 : Box.replay (testDisk 30) 14 4 10 p14_4_8 b14_4_8 = true := by
  unfold p14_4_8
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_16, h14_4_17⟩

def b14_4_9 : Box := (b14_4_4.contract 14 4).bisect.2


def p14_4_9 : Plan := (.split (.split (.leaf (.leaf 221894404)) (.leaf (.leaf 220597930))) (.split (.leaf (.leaf 173059872)) (.leaf (.leaf 244540280))))

theorem h14_4_9 : Box.replay (testDisk 30) 14 4 10 p14_4_9 b14_4_9 = true := by decide +kernel


def p14_4_4 : Plan := .split p14_4_8 p14_4_9

theorem h14_4_4 : Box.replay (testDisk 30) 14 4 10 p14_4_4 b14_4_4 = true := by
  unfold p14_4_4
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_8, h14_4_9⟩

def b14_4_5 : Box := (b14_4_2.contract 14 4).bisect.2


def p14_4_5 : Plan := (.split (.split (.leaf (.leaf 261072789)) (.split (.split (.split (.leaf (.leaf 379946962)) (.leaf (.split (.split (.leaf 343773096) (.leaf 452435702)) (.leaf 502037030)))) (.split (.leaf (.leaf 254849385)) (.leaf (.leaf 294157113)))) (.split (.leaf (.leaf 368046078)) (.split (.leaf (.leaf 261752266)) (.leaf (.leaf 252439058)))))) (.split (.split (.leaf (.leaf 112288112)) (.split (.leaf (.leaf 132354987)) (.leaf (.leaf 65734591)))) (.split (.leaf (.leaf 367412148)) (.leaf (.leaf 173703632)))))

theorem h14_4_5 : Box.replay (testDisk 30) 14 4 10 p14_4_5 b14_4_5 = true := by decide +kernel


def p14_4_2 : Plan := .split p14_4_4 p14_4_5

theorem h14_4_2 : Box.replay (testDisk 30) 14 4 10 p14_4_2 b14_4_2 = true := by
  unfold p14_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_4, h14_4_5⟩

def b14_4_3 : Box := (b14_4_1.contract 14 4).bisect.2

def b14_4_6 : Box := (b14_4_3.contract 14 4).bisect.1

def b14_4_12 : Box := (b14_4_6.contract 14 4).bisect.1


def p14_4_12 : Plan := (.split (.split (.leaf (.leaf 514818174)) (.leaf (.split (.split (.split (.leaf 435472296) (.leaf 489831770)) (.leaf 505648167)) (.split (.leaf 534921669) (.leaf 562172544))))) (.split (.leaf (.split (.split (.leaf 415819032) (.leaf 499886421)) (.leaf 528223755))) (.leaf (.split (.leaf 497789908) (.leaf 564838055)))))

theorem h14_4_12 : Box.replay (testDisk 30) 14 4 10 p14_4_12 b14_4_12 = true := by decide +kernel

def b14_4_13 : Box := (b14_4_6.contract 14 4).bisect.2


def p14_4_13 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 406647680) (.leaf 524085720))) (.leaf (.split (.leaf 420888305) (.leaf 533815234)))) (.split (.leaf (.leaf 398903224)) (.leaf (.split (.leaf 409807852) (.leaf 529027328))))) (.leaf (.split (.split (.leaf 362534726) (.leaf 489782032)) (.leaf 519746945)))) (.split (.leaf (.leaf 504391464)) (.split (.leaf (.split (.leaf 370485458) (.leaf 534076668))) (.leaf (.leaf 506028800)))))

theorem h14_4_13 : Box.replay (testDisk 30) 14 4 10 p14_4_13 b14_4_13 = true := by decide +kernel


def p14_4_6 : Plan := .split p14_4_12 p14_4_13

theorem h14_4_6 : Box.replay (testDisk 30) 14 4 10 p14_4_6 b14_4_6 = true := by
  unfold p14_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_12, h14_4_13⟩

def b14_4_7 : Box := (b14_4_3.contract 14 4).bisect.2

def b14_4_14 : Box := (b14_4_7.contract 14 4).bisect.1

def b14_4_28 : Box := (b14_4_14.contract 14 4).bisect.1

def b14_4_56 : Box := (b14_4_28.contract 14 4).bisect.1


def p14_4_56 : Plan := (.split (.split (.leaf (.split (.split (.leaf 391676931) (.leaf 494931832)) (.leaf 523252736))) (.leaf (.split (.leaf 336247474) (.leaf 509814706)))) (.split (.split (.split (.leaf (.split (.leaf 374887010) (.leaf 530225871))) (.leaf (.split (.split (.split (.leaf 279708032) (.leaf 402457517)) (.leaf 488418063)) (.leaf 531226192)))) (.split (.leaf (.leaf 375116491)) (.leaf (.split (.leaf 298485531) (.leaf 527758036))))) (.leaf (.split (.leaf 359526266) (.leaf 539089164)))))

theorem h14_4_56 : Box.replay (testDisk 30) 14 4 10 p14_4_56 b14_4_56 = true := by decide +kernel

def b14_4_57 : Box := (b14_4_28.contract 14 4).bisect.2


def p14_4_57 : Plan := (.split (.leaf (.split (.leaf 333461650) (.leaf 507432986))) (.split (.split (.leaf (.split (.split (.split (.leaf 283511121) (.leaf 388733371)) (.leaf 467062337)) (.leaf 520485515))) (.leaf (.split (.leaf 320121309) (.leaf 521786606)))) (.leaf (.split (.leaf 277093274) (.leaf 513190146)))))

theorem h14_4_57 : Box.replay (testDisk 30) 14 4 10 p14_4_57 b14_4_57 = true := by decide +kernel


def p14_4_28 : Plan := .split p14_4_56 p14_4_57

theorem h14_4_28 : Box.replay (testDisk 30) 14 4 10 p14_4_28 b14_4_28 = true := by
  unfold p14_4_28
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_56, h14_4_57⟩

def b14_4_29 : Box := (b14_4_14.contract 14 4).bisect.2


def p14_4_29 : Plan := (.split (.leaf (.leaf 426334980)) (.split (.leaf (.leaf 294699432)) (.leaf (.leaf 514573916))))

theorem h14_4_29 : Box.replay (testDisk 30) 14 4 10 p14_4_29 b14_4_29 = true := by decide +kernel


def p14_4_14 : Plan := .split p14_4_28 p14_4_29

theorem h14_4_14 : Box.replay (testDisk 30) 14 4 10 p14_4_14 b14_4_14 = true := by
  unfold p14_4_14
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_28, h14_4_29⟩

def b14_4_15 : Box := (b14_4_7.contract 14 4).bisect.2

def b14_4_30 : Box := (b14_4_15.contract 14 4).bisect.1


def p14_4_30 : Plan := (.split (.leaf (.leaf 507141706)) (.split (.leaf (.split (.leaf 294517727) (.leaf 547830707))) (.leaf (.leaf 509623852))))

theorem h14_4_30 : Box.replay (testDisk 30) 14 4 10 p14_4_30 b14_4_30 = true := by decide +kernel

def b14_4_31 : Box := (b14_4_15.contract 14 4).bisect.2


def p14_4_31 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.split (.leaf 216089749) (.leaf 358299248)) (.leaf 460710277)) (.leaf 526450196))) (.leaf (.leaf 345869215))) (.split (.leaf (.split (.split (.leaf 237077655) (.leaf 457975557)) (.leaf 522998878))) (.split (.split (.leaf (.split (.leaf 238577829) (.leaf 542353308))) (.leaf (.split (.split (.split (.split (.leaf 173469756) (.leaf 262063306)) (.leaf 336583183)) (.leaf 450234862)) (.leaf 527357551)))) (.leaf (.leaf 495045105))))) (.leaf (.leaf 423546048))) (.leaf (.split (.leaf 336119136) (.leaf 592676010))))

theorem h14_4_31 : Box.replay (testDisk 30) 14 4 10 p14_4_31 b14_4_31 = true := by decide +kernel


def p14_4_15 : Plan := .split p14_4_30 p14_4_31

theorem h14_4_15 : Box.replay (testDisk 30) 14 4 10 p14_4_15 b14_4_15 = true := by
  unfold p14_4_15
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_30, h14_4_31⟩


def p14_4_7 : Plan := .split p14_4_14 p14_4_15

theorem h14_4_7 : Box.replay (testDisk 30) 14 4 10 p14_4_7 b14_4_7 = true := by
  unfold p14_4_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_14, h14_4_15⟩


def p14_4_3 : Plan := .split p14_4_6 p14_4_7

theorem h14_4_3 : Box.replay (testDisk 30) 14 4 10 p14_4_3 b14_4_3 = true := by
  unfold p14_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_6, h14_4_7⟩


def p14_4_1 : Plan := .split p14_4_2 p14_4_3

theorem h14_4_1 : Box.replay (testDisk 30) 14 4 10 p14_4_1 b14_4_1 = true := by
  unfold p14_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h14_4_2, h14_4_3⟩


theorem ok14_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 14 4 (14-4) plan = true :=
  ⟨p14_4_1, h14_4_1⟩

end Borcea.Far.Replay
