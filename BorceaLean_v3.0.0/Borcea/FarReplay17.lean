import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b17_2_1 : Box := Box.initial 17 2


def p17_2_1 : Plan := (.split (.split (.leaf (.leaf 467389110)) (.split (.split (.leaf (.leaf 562086684)) (.leaf (.leaf 612527284))) (.leaf (.split (.leaf 392159127) (.leaf 605715436))))) (.split (.leaf (.leaf 246458054)) (.leaf (.leaf 332678928))))

theorem h17_2_1 : Box.replay (testDisk 30) 17 2 15 p17_2_1 b17_2_1 = true := by decide +kernel


theorem ok17_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 17 2 (17-2) plan = true :=
  ⟨p17_2_1, h17_2_1⟩
def b17_3_1 : Box := Box.initial 17 3

def b17_3_2 : Box := (b17_3_1.contract 17 3).bisect.1


def p17_3_2 : Plan := (.split (.split (.split (.leaf (.leaf 537401040)) (.leaf (.leaf 430691147))) (.split (.leaf (.leaf 397225928)) (.split (.split (.leaf (.split (.leaf 379070963) (.leaf 530080232))) (.leaf (.leaf 423254536))) (.leaf (.leaf 482075921))))) (.split (.split (.split (.split (.split (.leaf (.leaf 483761736)) (.leaf (.split (.leaf 506721975) (.leaf 644250994)))) (.split (.leaf (.leaf 460272018)) (.leaf (.leaf 499298016)))) (.leaf (.leaf 505787002))) (.split (.leaf (.split (.leaf 508862000) (.leaf 687649115))) (.leaf (.split (.leaf 517623321) (.leaf 690839782))))) (.split (.leaf (.leaf 417151744)) (.leaf (.leaf 418596472)))))

theorem h17_3_2 : Box.replay (testDisk 30) 17 3 14 p17_3_2 b17_3_2 = true := by decide +kernel

def b17_3_3 : Box := (b17_3_1.contract 17 3).bisect.2


def p17_3_3 : Plan := (.split (.split (.leaf (.leaf 161961949)) (.leaf (.leaf 428760752))) (.leaf (.leaf 282532528)))

theorem h17_3_3 : Box.replay (testDisk 30) 17 3 14 p17_3_3 b17_3_3 = true := by decide +kernel


def p17_3_1 : Plan := .split p17_3_2 p17_3_3

theorem h17_3_1 : Box.replay (testDisk 30) 17 3 14 p17_3_1 b17_3_1 = true := by
  unfold p17_3_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_3_2, h17_3_3⟩


theorem ok17_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 17 3 (17-3) plan = true :=
  ⟨p17_3_1, h17_3_1⟩
def b17_4_1 : Box := Box.initial 17 4

def b17_4_2 : Box := (b17_4_1.contract 17 4).bisect.1

def b17_4_4 : Box := (b17_4_2.contract 17 4).bisect.1


def p17_4_4 : Plan := (.split (.leaf (.leaf 235358159)) (.split (.split (.split (.leaf (.leaf 413324728)) (.split (.split (.split (.leaf (.leaf 488148865)) (.leaf (.split (.split (.leaf 410078936) (.leaf 508241504)) (.leaf 539803776)))) (.leaf (.split (.split (.leaf 403237180) (.leaf 503268992)) (.leaf 531502982)))) (.leaf (.leaf 463855992)))) (.split (.leaf (.leaf 307579084)) (.leaf (.leaf 415482760)))) (.leaf (.split (.split (.split (.split (.leaf 310912524) (.leaf 348144771)) (.leaf 381901178)) (.leaf 439972384)) (.leaf 508129837)))))

theorem h17_4_4 : Box.replay (testDisk 30) 17 4 13 p17_4_4 b17_4_4 = true := by decide +kernel

def b17_4_5 : Box := (b17_4_2.contract 17 4).bisect.2


def p17_4_5 : Plan := (.split (.split (.split (.leaf (.leaf 189374652)) (.leaf (.leaf 241797128))) (.leaf (.leaf 165124702))) (.leaf (.split (.leaf 279545478) (.leaf 495894510))))

theorem h17_4_5 : Box.replay (testDisk 30) 17 4 13 p17_4_5 b17_4_5 = true := by decide +kernel


def p17_4_2 : Plan := .split p17_4_4 p17_4_5

theorem h17_4_2 : Box.replay (testDisk 30) 17 4 13 p17_4_2 b17_4_2 = true := by
  unfold p17_4_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_4, h17_4_5⟩

def b17_4_3 : Box := (b17_4_1.contract 17 4).bisect.2

def b17_4_6 : Box := (b17_4_3.contract 17 4).bisect.1

def b17_4_12 : Box := (b17_4_6.contract 17 4).bisect.1

def b17_4_24 : Box := (b17_4_12.contract 17 4).bisect.1

def b17_4_48 : Box := (b17_4_24.contract 17 4).bisect.1

def b17_4_96 : Box := (b17_4_48.contract 17 4).bisect.1

def b17_4_192 : Box := (b17_4_96.contract 17 4).bisect.1

def b17_4_384 : Box := (b17_4_192.contract 17 4).bisect.1


def p17_4_384 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 356491448) (.leaf 419865528)) (.leaf 470925477)) (.leaf 512467824)) (.leaf 556120057))) (.leaf (.split (.split (.leaf 362042032) (.leaf 512456351)) (.leaf 554419568)))) (.leaf (.split (.leaf 437535303) (.leaf 569968049))))

theorem h17_4_384 : Box.replay (testDisk 30) 17 4 13 p17_4_384 b17_4_384 = true := by decide +kernel

def b17_4_385 : Box := (b17_4_192.contract 17 4).bisect.2


def p17_4_385 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 333997890) (.leaf 513822720)) (.leaf 561906172))) (.leaf (.split (.split (.split (.leaf 312487834) (.leaf 457102291)) (.leaf 514071622)) (.leaf 565022929)))) (.split (.leaf (.split (.split (.leaf 305894504) (.leaf 509014339)) (.leaf 557004450))) (.leaf (.split (.split (.leaf 305124066) (.leaf 513238631)) (.leaf 564393004))))) (.leaf (.split (.split (.leaf 347932960) (.leaf 517831751)) (.leaf 566847576))))

theorem h17_4_385 : Box.replay (testDisk 30) 17 4 13 p17_4_385 b17_4_385 = true := by decide +kernel


def p17_4_192 : Plan := .split p17_4_384 p17_4_385

theorem h17_4_192 : Box.replay (testDisk 30) 17 4 13 p17_4_192 b17_4_192 = true := by
  unfold p17_4_192
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_384, h17_4_385⟩

def b17_4_193 : Box := (b17_4_96.contract 17 4).bisect.2


def p17_4_193 : Plan := (.split (.leaf (.split (.split (.leaf 319801088) (.leaf 502746111)) (.leaf 544075438))) (.split (.leaf (.split (.split (.split (.leaf 267634301) (.leaf 424994246)) (.leaf 506047736)) (.leaf 557122460))) (.leaf (.split (.leaf 306178814) (.leaf 558925635)))))

theorem h17_4_193 : Box.replay (testDisk 30) 17 4 13 p17_4_193 b17_4_193 = true := by decide +kernel


def p17_4_96 : Plan := .split p17_4_192 p17_4_193

theorem h17_4_96 : Box.replay (testDisk 30) 17 4 13 p17_4_96 b17_4_96 = true := by
  unfold p17_4_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_192, h17_4_193⟩

def b17_4_97 : Box := (b17_4_48.contract 17 4).bisect.2


def p17_4_97 : Plan := (.split (.leaf (.split (.split (.split (.leaf 383321228) (.leaf 494002144)) (.leaf 522285926)) (.split (.leaf 568987386) (.leaf 610706785)))) (.leaf (.split (.split (.split (.split (.leaf 297644870) (.leaf 368909247)) (.leaf 429009804)) (.leaf 504702673)) (.leaf 551626076))))

theorem h17_4_97 : Box.replay (testDisk 30) 17 4 13 p17_4_97 b17_4_97 = true := by decide +kernel


def p17_4_48 : Plan := .split p17_4_96 p17_4_97

theorem h17_4_48 : Box.replay (testDisk 30) 17 4 13 p17_4_48 b17_4_48 = true := by
  unfold p17_4_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_96, h17_4_97⟩

def b17_4_49 : Box := (b17_4_24.contract 17 4).bisect.2

def b17_4_98 : Box := (b17_4_49.contract 17 4).bisect.1


def p17_4_98 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.split (.leaf 296964748) (.leaf 453935240)) (.leaf 515215122)) (.leaf 568914064))) (.leaf (.split (.split (.split (.leaf 302062000) (.leaf 466458460)) (.leaf 520439477)) (.leaf 577406006)))) (.leaf (.split (.split (.split (.leaf 312301132) (.leaf 461988363)) (.leaf 517856474)) (.leaf 572533754)))) (.leaf (.split (.leaf 417502360) (.leaf 600671204)))) (.split (.leaf (.split (.leaf 512179308) (.leaf 650316934))) (.leaf (.split (.split (.split (.leaf 302841535) (.leaf 471768822)) (.leaf 523945480)) (.leaf 583828428)))))

theorem h17_4_98 : Box.replay (testDisk 30) 17 4 13 p17_4_98 b17_4_98 = true := by decide +kernel

def b17_4_99 : Box := (b17_4_49.contract 17 4).bisect.2


def p17_4_99 : Plan := (.split (.split (.leaf (.split (.split (.leaf 327284645) (.leaf 517490012)) (.leaf 568987386))) (.leaf (.split (.split (.split (.leaf 296176694) (.leaf 459400206)) (.leaf 518819888)) (.leaf 575537646)))) (.split (.leaf (.split (.leaf 291315473) (.leaf 562058584))) (.leaf (.leaf 524208188))))

theorem h17_4_99 : Box.replay (testDisk 30) 17 4 13 p17_4_99 b17_4_99 = true := by decide +kernel


def p17_4_49 : Plan := .split p17_4_98 p17_4_99

theorem h17_4_49 : Box.replay (testDisk 30) 17 4 13 p17_4_49 b17_4_49 = true := by
  unfold p17_4_49
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_98, h17_4_99⟩


def p17_4_24 : Plan := .split p17_4_48 p17_4_49

theorem h17_4_24 : Box.replay (testDisk 30) 17 4 13 p17_4_24 b17_4_24 = true := by
  unfold p17_4_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_48, h17_4_49⟩

def b17_4_25 : Box := (b17_4_12.contract 17 4).bisect.2


def p17_4_25 : Plan := (.split (.split (.leaf (.leaf 511503532)) (.leaf (.split (.leaf 318086922) (.leaf 549694740)))) (.split (.leaf (.leaf 354989048)) (.leaf (.leaf 491516960))))

theorem h17_4_25 : Box.replay (testDisk 30) 17 4 13 p17_4_25 b17_4_25 = true := by decide +kernel


def p17_4_12 : Plan := .split p17_4_24 p17_4_25

theorem h17_4_12 : Box.replay (testDisk 30) 17 4 13 p17_4_12 b17_4_12 = true := by
  unfold p17_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_24, h17_4_25⟩

def b17_4_13 : Box := (b17_4_6.contract 17 4).bisect.2

def b17_4_26 : Box := (b17_4_13.contract 17 4).bisect.1


def p17_4_26 : Plan := (.split (.split (.split (.leaf (.split (.leaf 407815007) (.leaf 565170888))) (.leaf (.split (.leaf 319572943) (.leaf 543061807)))) (.leaf (.split (.leaf 350981820) (.leaf 544116452)))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 306329742) (.leaf 385991370)) (.leaf 448934720)) (.leaf 513331640)) (.leaf 565170888))) (.leaf (.split (.split (.leaf 248569076) (.leaf 502673658)) (.leaf 554643015)))) (.leaf (.split (.split (.split (.leaf 268805068) (.leaf 408294871)) (.leaf 500020528)) (.leaf 547729198)))))

theorem h17_4_26 : Box.replay (testDisk 30) 17 4 13 p17_4_26 b17_4_26 = true := by decide +kernel

def b17_4_27 : Box := (b17_4_13.contract 17 4).bisect.2


def p17_4_27 : Plan := (.split (.leaf (.split (.leaf 267431750) (.leaf 526054950))) (.leaf (.leaf 443741788)))

theorem h17_4_27 : Box.replay (testDisk 30) 17 4 13 p17_4_27 b17_4_27 = true := by decide +kernel


def p17_4_13 : Plan := .split p17_4_26 p17_4_27

theorem h17_4_13 : Box.replay (testDisk 30) 17 4 13 p17_4_13 b17_4_13 = true := by
  unfold p17_4_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_26, h17_4_27⟩


def p17_4_6 : Plan := .split p17_4_12 p17_4_13

theorem h17_4_6 : Box.replay (testDisk 30) 17 4 13 p17_4_6 b17_4_6 = true := by
  unfold p17_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_12, h17_4_13⟩

def b17_4_7 : Box := (b17_4_3.contract 17 4).bisect.2


def p17_4_7 : Plan := (.split (.split (.leaf (.leaf 532664876)) (.split (.leaf (.split (.leaf 315511200) (.leaf 585373571))) (.leaf (.leaf 569359069)))) (.split (.split (.split (.leaf (.split (.split (.split (.leaf 282396006) (.leaf 455876242)) (.leaf 519610467)) (.leaf 579366354))) (.leaf (.split (.split (.leaf 302994445) (.leaf 517351714)) (.leaf 573038166)))) (.leaf (.leaf 445757790))) (.leaf (.leaf 447766772))))

theorem h17_4_7 : Box.replay (testDisk 30) 17 4 13 p17_4_7 b17_4_7 = true := by decide +kernel


def p17_4_3 : Plan := .split p17_4_6 p17_4_7

theorem h17_4_3 : Box.replay (testDisk 30) 17 4 13 p17_4_3 b17_4_3 = true := by
  unfold p17_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_6, h17_4_7⟩


def p17_4_1 : Plan := .split p17_4_2 p17_4_3

theorem h17_4_1 : Box.replay (testDisk 30) 17 4 13 p17_4_1 b17_4_1 = true := by
  unfold p17_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_4_2, h17_4_3⟩


theorem ok17_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 17 4 (17-4) plan = true :=
  ⟨p17_4_1, h17_4_1⟩
def b17_5_1 : Box := Box.initial 17 5

def b17_5_2 : Box := (b17_5_1.contract 17 5).bisect.1

def b17_5_4 : Box := (b17_5_2.contract 17 5).bisect.1


def p17_5_4 : Plan := (.split (.split (.split (.leaf (.leaf 189693646)) (.split (.split (.leaf (.leaf 102640152)) (.leaf (.leaf 149112517))) (.leaf (.leaf 206759140)))) (.split (.split (.split (.leaf (.split (.leaf 183109836) (.leaf 360213169))) (.leaf (.split (.split (.leaf 224599326) (.leaf 344625324)) (.leaf 437383120)))) (.leaf (.split (.leaf 276369184) (.leaf 462624266)))) (.split (.leaf (.leaf 213850462)) (.leaf (.split (.leaf 187899196) (.leaf 400688658)))))) (.split (.leaf (.leaf 227925411)) (.split (.leaf (.leaf 295093440)) (.leaf (.split (.split (.leaf 164686272) (.leaf 283596886)) (.leaf 373819198))))))

theorem h17_5_4 : Box.replay (testDisk 30) 17 5 12 p17_5_4 b17_5_4 = true := by decide +kernel

def b17_5_5 : Box := (b17_5_2.contract 17 5).bisect.2


def p17_5_5 : Plan := (.split (.split (.leaf (.leaf 89135115)) (.leaf (.leaf 174773984))) (.split (.split (.leaf (.leaf 91435673)) (.split (.leaf (.leaf 110471406)) (.leaf (.leaf 51607963)))) (.leaf (.split (.split (.leaf 108827004) (.leaf 230982072)) (.leaf 331348059)))))

theorem h17_5_5 : Box.replay (testDisk 30) 17 5 12 p17_5_5 b17_5_5 = true := by decide +kernel


def p17_5_2 : Plan := .split p17_5_4 p17_5_5

theorem h17_5_2 : Box.replay (testDisk 30) 17 5 12 p17_5_2 b17_5_2 = true := by
  unfold p17_5_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_5_4, h17_5_5⟩

def b17_5_3 : Box := (b17_5_1.contract 17 5).bisect.2


def p17_5_3 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 291193112) (.leaf 425978016)) (.leaf 487212228))) (.leaf (.split (.leaf 280507350) (.leaf 484142076)))) (.leaf (.split (.leaf 312711587) (.leaf 498345392)))) (.split (.split (.split (.split (.leaf (.leaf 264297577)) (.leaf (.leaf 291896990))) (.split (.leaf (.leaf 280989776)) (.leaf (.leaf 267318485)))) (.split (.leaf (.leaf 260255940)) (.leaf (.split (.leaf 200387742) (.leaf 466243907))))) (.split (.leaf (.leaf 324275356)) (.split (.leaf (.leaf 294859796)) (.leaf (.leaf 431864731))))))

theorem h17_5_3 : Box.replay (testDisk 30) 17 5 12 p17_5_3 b17_5_3 = true := by decide +kernel


def p17_5_1 : Plan := .split p17_5_2 p17_5_3

theorem h17_5_1 : Box.replay (testDisk 30) 17 5 12 p17_5_1 b17_5_1 = true := by
  unfold p17_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h17_5_2, h17_5_3⟩


theorem ok17_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 17 5 (17-5) plan = true :=
  ⟨p17_5_1, h17_5_1⟩

end Borcea.Far.Replay
