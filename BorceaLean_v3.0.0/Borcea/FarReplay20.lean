import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b20_2_1 : Box := Box.initial 20 2


def p20_2_1 : Plan := (.split (.split (.leaf (.leaf 513252938)) (.leaf (.split (.split (.split (.split (.leaf 377807616) (.leaf 426216192)) (.leaf 468282284)) (.leaf 536257096)) (.split (.leaf 630107810) (.leaf 690104904))))) (.split (.leaf (.leaf 276814521)) (.leaf (.leaf 341200722))))

theorem h20_2_1 : Box.replay (testDisk 30) 20 2 18 p20_2_1 b20_2_1 = true := by decide +kernel


theorem ok20_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 20 2 (20-2) plan = true :=
  ⟨p20_2_1, h20_2_1⟩
def b20_3_1 : Box := Box.initial 20 3


def p20_3_1 : Plan := (.split (.split (.split (.leaf (.leaf 524487168)) (.split (.leaf (.leaf 475128232)) (.leaf (.leaf 318368335)))) (.split (.split (.leaf (.split (.leaf 443215832) (.leaf 598579457))) (.leaf (.split (.leaf 553213784) (.leaf 702747952)))) (.leaf (.leaf 462530128)))) (.split (.split (.leaf (.leaf 254997075)) (.leaf (.leaf 456491618))) (.leaf (.leaf 339501248))))

theorem h20_3_1 : Box.replay (testDisk 30) 20 3 17 p20_3_1 b20_3_1 = true := by decide +kernel


theorem ok20_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 20 3 (20-3) plan = true :=
  ⟨p20_3_1, h20_3_1⟩
def b20_4_1 : Box := Box.initial 20 4

def b20_4_2 : Box := (b20_4_1.contract 20 4).bisect.1


def p20_4_2 : Plan := (.split (.split (.leaf (.leaf 343081754)) (.split (.split (.split (.leaf (.leaf 498824828)) (.split (.leaf (.split (.leaf 441160848) (.leaf 561923904))) (.leaf (.split (.split (.leaf 360782054) (.leaf 508090119)) (.leaf 545237390))))) (.leaf (.leaf 513764584))) (.split (.split (.leaf (.leaf 382714648)) (.leaf (.split (.leaf 308592424) (.leaf 532145112)))) (.leaf (.leaf 388507504))))) (.split (.split (.leaf (.leaf 173632688)) (.leaf (.leaf 213386109))) (.leaf (.split (.leaf 282775888) (.leaf 511913470)))))

theorem h20_4_2 : Box.replay (testDisk 30) 20 4 16 p20_4_2 b20_4_2 = true := by decide +kernel

def b20_4_3 : Box := (b20_4_1.contract 20 4).bisect.2

def b20_4_6 : Box := (b20_4_3.contract 20 4).bisect.1

def b20_4_12 : Box := (b20_4_6.contract 20 4).bisect.1

def b20_4_24 : Box := (b20_4_12.contract 20 4).bisect.1

def b20_4_48 : Box := (b20_4_24.contract 20 4).bisect.1


def p20_4_48 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 392199960) (.leaf 456510826)) (.leaf 501006582)) (.leaf 528130723)) (.split (.split (.leaf 574685824) (.leaf 596201050)) (.split (.leaf 616894247) (.split (.leaf 636231184) (.leaf 645709332)))))) (.leaf (.leaf 514517324))) (.leaf (.split (.split (.split (.leaf 324910768) (.leaf 458083751)) (.leaf 516752992)) (.leaf 563822265))))

theorem h20_4_48 : Box.replay (testDisk 30) 20 4 16 p20_4_48 b20_4_48 = true := by decide +kernel

def b20_4_49 : Box := (b20_4_24.contract 20 4).bisect.2


def p20_4_49 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 372350904) (.leaf 507004765)) (.leaf 539864514)) (.split (.leaf 598321234) (.leaf 648918906)))) (.leaf (.split (.leaf 462778088) (.leaf 609613184)))) (.leaf (.split (.leaf 352216976) (.leaf 595937840))))

theorem h20_4_49 : Box.replay (testDisk 30) 20 4 16 p20_4_49 b20_4_49 = true := by decide +kernel


def p20_4_24 : Plan := .split p20_4_48 p20_4_49

theorem h20_4_24 : Box.replay (testDisk 30) 20 4 16 p20_4_24 b20_4_24 = true := by
  unfold p20_4_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_4_48, h20_4_49⟩

def b20_4_25 : Box := (b20_4_12.contract 20 4).bisect.2


def p20_4_25 : Plan := (.leaf (.split (.split (.split (.split (.leaf 393524796) (.leaf 455481224)) (.leaf 504170356)) (.leaf 532061903)) (.split (.leaf 581578515) (.split (.leaf 625159172) (.leaf 645049877)))))

theorem h20_4_25 : Box.replay (testDisk 30) 20 4 16 p20_4_25 b20_4_25 = true := by decide +kernel


def p20_4_12 : Plan := .split p20_4_24 p20_4_25

theorem h20_4_12 : Box.replay (testDisk 30) 20 4 16 p20_4_12 b20_4_12 = true := by
  unfold p20_4_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_4_24, h20_4_25⟩

def b20_4_13 : Box := (b20_4_6.contract 20 4).bisect.2


def p20_4_13 : Plan := (.split (.leaf (.split (.leaf 319770590) (.leaf 566023877))) (.leaf (.split (.split (.split (.split (.leaf 250464980) (.leaf 333464128)) (.leaf 402821008)) (.leaf 503866226)) (.leaf 553497986))))

theorem h20_4_13 : Box.replay (testDisk 30) 20 4 16 p20_4_13 b20_4_13 = true := by decide +kernel


def p20_4_6 : Plan := .split p20_4_12 p20_4_13

theorem h20_4_6 : Box.replay (testDisk 30) 20 4 16 p20_4_6 b20_4_6 = true := by
  unfold p20_4_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_4_12, h20_4_13⟩

def b20_4_7 : Box := (b20_4_3.contract 20 4).bisect.2


def p20_4_7 : Plan := (.split (.leaf (.split (.split (.split (.leaf 366979258) (.leaf 516307606)) (.leaf 557559962)) (.split (.leaf 628350880) (.leaf 686893103)))) (.leaf (.split (.split (.split (.split (.leaf 333063614) (.leaf 435356288)) (.leaf 506016599)) (.leaf 545358596)) (.split (.leaf 612532959) (.leaf 669236696)))))

theorem h20_4_7 : Box.replay (testDisk 30) 20 4 16 p20_4_7 b20_4_7 = true := by decide +kernel


def p20_4_3 : Plan := .split p20_4_6 p20_4_7

theorem h20_4_3 : Box.replay (testDisk 30) 20 4 16 p20_4_3 b20_4_3 = true := by
  unfold p20_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_4_6, h20_4_7⟩


def p20_4_1 : Plan := .split p20_4_2 p20_4_3

theorem h20_4_1 : Box.replay (testDisk 30) 20 4 16 p20_4_1 b20_4_1 = true := by
  unfold p20_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_4_2, h20_4_3⟩


theorem ok20_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 20 4 (20-4) plan = true :=
  ⟨p20_4_1, h20_4_1⟩
def b20_5_1 : Box := Box.initial 20 5

def b20_5_2 : Box := (b20_5_1.contract 20 5).bisect.1


def p20_5_2 : Plan := (.split (.split (.leaf (.leaf 207016618)) (.split (.split (.split (.leaf (.leaf 369240898)) (.split (.split (.leaf (.split (.leaf 440787078) (.leaf 514881347))) (.leaf (.leaf 420603068))) (.leaf (.leaf 477725401)))) (.split (.leaf (.leaf 280109556)) (.leaf (.leaf 374604000)))) (.leaf (.split (.leaf 328176802) (.leaf 494799098))))) (.split (.split (.split (.leaf (.leaf 142316914)) (.leaf (.leaf 266799082))) (.leaf (.leaf 129435884))) (.leaf (.leaf 233826482))))

theorem h20_5_2 : Box.replay (testDisk 30) 20 5 15 p20_5_2 b20_5_2 = true := by decide +kernel

def b20_5_3 : Box := (b20_5_1.contract 20 5).bisect.2

def b20_5_6 : Box := (b20_5_3.contract 20 5).bisect.1

def b20_5_12 : Box := (b20_5_6.contract 20 5).bisect.1

def b20_5_24 : Box := (b20_5_12.contract 20 5).bisect.1


def p20_5_24 : Plan := (.split (.split (.split (.leaf (.leaf 417696869)) (.leaf (.split (.split (.split (.leaf 301402247) (.leaf 419664723)) (.leaf 488316073)) (.leaf 520698327)))) (.leaf (.split (.split (.leaf 372539504) (.leaf 496639456)) (.leaf 525787251)))) (.leaf (.split (.leaf 323661973) (.leaf 516840074))))

theorem h20_5_24 : Box.replay (testDisk 30) 20 5 15 p20_5_24 b20_5_24 = true := by decide +kernel

def b20_5_25 : Box := (b20_5_12.contract 20 5).bisect.2

def b20_5_50 : Box := (b20_5_25.contract 20 5).bisect.1


def p20_5_50 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 296966024) (.leaf 532266186))) (.split (.leaf (.leaf 427319392)) (.leaf (.split (.split (.leaf 249425768) (.leaf 493960074)) (.leaf 535413634))))) (.leaf (.leaf 490482610))) (.split (.split (.leaf (.leaf 339529868)) (.leaf (.split (.split (.leaf 252919764) (.leaf 492864703)) (.leaf 532895138)))) (.leaf (.leaf 392848992)))) (.split (.leaf (.leaf 496850664)) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 203357688) (.leaf 305542688)) (.leaf 390110057)) (.leaf 491293460)) (.leaf 535198888))) (.leaf (.leaf 520473743))) (.leaf (.leaf 501766130)))))

theorem h20_5_50 : Box.replay (testDisk 30) 20 5 15 p20_5_50 b20_5_50 = true := by decide +kernel

def b20_5_51 : Box := (b20_5_25.contract 20 5).bisect.2

def b20_5_102 : Box := (b20_5_51.contract 20 5).bisect.1

def b20_5_204 : Box := (b20_5_102.contract 20 5).bisect.1


def p20_5_204 : Plan := (.split (.leaf (.split (.split (.split (.leaf 251291999) (.leaf 399528366)) (.leaf 489680178)) (.leaf 527805118))) (.leaf (.split (.leaf 282534816) (.leaf 527767408))))

theorem h20_5_204 : Box.replay (testDisk 30) 20 5 15 p20_5_204 b20_5_204 = true := by decide +kernel

def b20_5_205 : Box := (b20_5_102.contract 20 5).bisect.2


def p20_5_205 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 219633692) (.leaf 491034996)) (.leaf 532862259))) (.leaf (.split (.split (.leaf 212738769) (.leaf 492643120)) (.leaf 536492851)))) (.leaf (.leaf 487752026))) (.split (.split (.leaf (.split (.leaf 235477312) (.leaf 531279744))) (.leaf (.split (.split (.leaf 225620872) (.leaf 492028184)) (.leaf 534371520)))) (.leaf (.split (.split (.split (.leaf 191194144) (.leaf 370722286)) (.leaf 487602864)) (.leaf 529965333)))))

theorem h20_5_205 : Box.replay (testDisk 30) 20 5 15 p20_5_205 b20_5_205 = true := by decide +kernel


def p20_5_102 : Plan := .split p20_5_204 p20_5_205

theorem h20_5_102 : Box.replay (testDisk 30) 20 5 15 p20_5_102 b20_5_102 = true := by
  unfold p20_5_102
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_204, h20_5_205⟩

def b20_5_103 : Box := (b20_5_51.contract 20 5).bisect.2


def p20_5_103 : Plan := (.split (.leaf (.leaf 297305276)) (.leaf (.leaf 519627201)))

theorem h20_5_103 : Box.replay (testDisk 30) 20 5 15 p20_5_103 b20_5_103 = true := by decide +kernel


def p20_5_51 : Plan := .split p20_5_102 p20_5_103

theorem h20_5_51 : Box.replay (testDisk 30) 20 5 15 p20_5_51 b20_5_51 = true := by
  unfold p20_5_51
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_102, h20_5_103⟩


def p20_5_25 : Plan := .split p20_5_50 p20_5_51

theorem h20_5_25 : Box.replay (testDisk 30) 20 5 15 p20_5_25 b20_5_25 = true := by
  unfold p20_5_25
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_50, h20_5_51⟩


def p20_5_12 : Plan := .split p20_5_24 p20_5_25

theorem h20_5_12 : Box.replay (testDisk 30) 20 5 15 p20_5_12 b20_5_12 = true := by
  unfold p20_5_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_24, h20_5_25⟩

def b20_5_13 : Box := (b20_5_6.contract 20 5).bisect.2

def b20_5_26 : Box := (b20_5_13.contract 20 5).bisect.1

def b20_5_52 : Box := (b20_5_26.contract 20 5).bisect.1


def p20_5_52 : Plan := (.leaf (.split (.leaf 363677093) (.leaf 519516770)))

theorem h20_5_52 : Box.replay (testDisk 30) 20 5 15 p20_5_52 b20_5_52 = true := by decide +kernel

def b20_5_53 : Box := (b20_5_26.contract 20 5).bisect.2

def b20_5_106 : Box := (b20_5_53.contract 20 5).bisect.1


def p20_5_106 : Plan := (.split (.split (.leaf (.split (.leaf 312567374) (.leaf 528002298))) (.split (.leaf (.split (.split (.split (.split (.leaf 199255753) (.leaf 293916110)) (.leaf 372722688)) (.leaf 487144932)) (.leaf 527549474))) (.leaf (.split (.split (.split (.leaf 207190785) (.leaf 372525488)) (.leaf 485538528)) (.leaf 525764762))))) (.split (.leaf (.leaf 310631659)) (.leaf (.split (.split (.split (.leaf 158708498) (.leaf 340782496)) (.leaf 468210110)) (.leaf 523075730)))))

theorem h20_5_106 : Box.replay (testDisk 30) 20 5 15 p20_5_106 b20_5_106 = true := by decide +kernel

def b20_5_107 : Box := (b20_5_53.contract 20 5).bisect.2


def p20_5_107 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 236290322) (.leaf 320028119)) (.leaf 386747654)) (.leaf 488557532)) (.leaf 526381816))) (.split (.leaf (.leaf 325601423)) (.leaf (.split (.leaf 209656949) (.leaf 519966735)))))

theorem h20_5_107 : Box.replay (testDisk 30) 20 5 15 p20_5_107 b20_5_107 = true := by decide +kernel


def p20_5_53 : Plan := .split p20_5_106 p20_5_107

theorem h20_5_53 : Box.replay (testDisk 30) 20 5 15 p20_5_53 b20_5_53 = true := by
  unfold p20_5_53
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_106, h20_5_107⟩


def p20_5_26 : Plan := .split p20_5_52 p20_5_53

theorem h20_5_26 : Box.replay (testDisk 30) 20 5 15 p20_5_26 b20_5_26 = true := by
  unfold p20_5_26
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_52, h20_5_53⟩

def b20_5_27 : Box := (b20_5_13.contract 20 5).bisect.2


def p20_5_27 : Plan := (.split (.leaf (.leaf 358494305)) (.leaf (.split (.split (.split (.split (.leaf 145113315) (.leaf 235347763)) (.leaf 311163212)) (.leaf 436514742)) (.leaf 512867538))))

theorem h20_5_27 : Box.replay (testDisk 30) 20 5 15 p20_5_27 b20_5_27 = true := by decide +kernel


def p20_5_13 : Plan := .split p20_5_26 p20_5_27

theorem h20_5_13 : Box.replay (testDisk 30) 20 5 15 p20_5_13 b20_5_13 = true := by
  unfold p20_5_13
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_26, h20_5_27⟩


def p20_5_6 : Plan := .split p20_5_12 p20_5_13

theorem h20_5_6 : Box.replay (testDisk 30) 20 5 15 p20_5_6 b20_5_6 = true := by
  unfold p20_5_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_12, h20_5_13⟩

def b20_5_7 : Box := (b20_5_3.contract 20 5).bisect.2

def b20_5_14 : Box := (b20_5_7.contract 20 5).bisect.1


def p20_5_14 : Plan := (.split (.leaf (.leaf 488657492)) (.split (.split (.split (.leaf (.split (.split (.leaf 238358000) (.leaf 498482272)) (.leaf 544391360))) (.leaf (.split (.split (.split (.leaf 201236458) (.leaf 388633629)) (.leaf 491946772)) (.leaf 536458745)))) (.leaf (.leaf 514362136))) (.leaf (.leaf 513172312))))

theorem h20_5_14 : Box.replay (testDisk 30) 20 5 15 p20_5_14 b20_5_14 = true := by decide +kernel

def b20_5_15 : Box := (b20_5_7.contract 20 5).bisect.2

def b20_5_30 : Box := (b20_5_15.contract 20 5).bisect.1

def b20_5_60 : Box := (b20_5_30.contract 20 5).bisect.1

def b20_5_120 : Box := (b20_5_60.contract 20 5).bisect.1


def p20_5_120 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 191195408) (.leaf 292843392)) (.leaf 376767604)) (.leaf 489571368)) (.leaf 532316174))) (.leaf (.split (.split (.split (.leaf 178966549) (.leaf 367271867)) (.leaf 487859072)) (.leaf 531002998)))) (.split (.leaf (.split (.split (.split (.split (.leaf 178324594) (.leaf 288463840)) (.leaf 381689928)) (.leaf 492317564)) (.leaf 539083720))) (.leaf (.leaf 537002116))))

theorem h20_5_120 : Box.replay (testDisk 30) 20 5 15 p20_5_120 b20_5_120 = true := by decide +kernel

def b20_5_121 : Box := (b20_5_60.contract 20 5).bisect.2


def p20_5_121 : Plan := (.split (.leaf (.split (.split (.split (.leaf 193366599) (.leaf 366118292)) (.leaf 486362234)) (.leaf 527221321))) (.leaf (.split (.split (.split (.leaf 187746864) (.leaf 376302152)) (.leaf 490593458)) (.leaf 534380100))))

theorem h20_5_121 : Box.replay (testDisk 30) 20 5 15 p20_5_121 b20_5_121 = true := by decide +kernel


def p20_5_60 : Plan := .split p20_5_120 p20_5_121

theorem h20_5_60 : Box.replay (testDisk 30) 20 5 15 p20_5_60 b20_5_60 = true := by
  unfold p20_5_60
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_120, h20_5_121⟩

def b20_5_61 : Box := (b20_5_30.contract 20 5).bisect.2


def p20_5_61 : Plan := (.split (.leaf (.leaf 537646141)) (.split (.leaf (.split (.leaf 182037624) (.leaf 525764762))) (.leaf (.leaf 558009024))))

theorem h20_5_61 : Box.replay (testDisk 30) 20 5 15 p20_5_61 b20_5_61 = true := by decide +kernel


def p20_5_30 : Plan := .split p20_5_60 p20_5_61

theorem h20_5_30 : Box.replay (testDisk 30) 20 5 15 p20_5_30 b20_5_30 = true := by
  unfold p20_5_30
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_60, h20_5_61⟩

def b20_5_31 : Box := (b20_5_15.contract 20 5).bisect.2


def p20_5_31 : Plan := (.split (.leaf (.leaf 536359578)) (.split (.leaf (.split (.split (.leaf 182037624) (.leaf 494256448)) (.leaf 541729787))) (.leaf (.leaf 557877248))))

theorem h20_5_31 : Box.replay (testDisk 30) 20 5 15 p20_5_31 b20_5_31 = true := by decide +kernel


def p20_5_15 : Plan := .split p20_5_30 p20_5_31

theorem h20_5_15 : Box.replay (testDisk 30) 20 5 15 p20_5_15 b20_5_15 = true := by
  unfold p20_5_15
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_30, h20_5_31⟩


def p20_5_7 : Plan := .split p20_5_14 p20_5_15

theorem h20_5_7 : Box.replay (testDisk 30) 20 5 15 p20_5_7 b20_5_7 = true := by
  unfold p20_5_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_14, h20_5_15⟩


def p20_5_3 : Plan := .split p20_5_6 p20_5_7

theorem h20_5_3 : Box.replay (testDisk 30) 20 5 15 p20_5_3 b20_5_3 = true := by
  unfold p20_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_6, h20_5_7⟩


def p20_5_1 : Plan := .split p20_5_2 p20_5_3

theorem h20_5_1 : Box.replay (testDisk 30) 20 5 15 p20_5_1 b20_5_1 = true := by
  unfold p20_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_5_2, h20_5_3⟩


theorem ok20_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 20 5 (20-5) plan = true :=
  ⟨p20_5_1, h20_5_1⟩
def b20_6_1 : Box := Box.initial 20 6

def b20_6_2 : Box := (b20_6_1.contract 20 6).bisect.1


def p20_6_2 : Plan := (.split (.split (.split (.leaf (.leaf 53266082)) (.leaf (.leaf 50162175))) (.split (.leaf (.leaf 161773560)) (.leaf (.leaf 119265557)))) (.split (.split (.leaf (.leaf 67706812)) (.split (.split (.leaf (.leaf 126169424)) (.leaf (.leaf 67364495))) (.split (.leaf (.leaf 158066214)) (.leaf (.leaf 58143927))))) (.split (.split (.split (.leaf (.leaf 35112192)) (.leaf (.leaf 77821544))) (.split (.split (.leaf (.leaf 22093640)) (.leaf (.leaf 24760378))) (.split (.split (.leaf (.leaf 259237850)) (.leaf (.leaf 4450104))) (.leaf (.leaf 447749816))))) (.split (.leaf (.leaf 371995584)) (.leaf (.leaf 40022333))))))

theorem h20_6_2 : Box.replay (testDisk 30) 20 6 14 p20_6_2 b20_6_2 = true := by decide +kernel

def b20_6_3 : Box := (b20_6_1.contract 20 6).bisect.2


def p20_6_3 : Plan := (.split (.split (.leaf (.leaf 187005072)) (.leaf (.leaf 142696272))) (.split (.split (.split (.leaf (.leaf 124670244)) (.leaf (.leaf 125219934))) (.split (.leaf (.leaf 406515070)) (.leaf (.leaf 94379664)))) (.split (.leaf (.leaf 439163746)) (.leaf (.split (.leaf 145555776) (.leaf 422004256))))))

theorem h20_6_3 : Box.replay (testDisk 30) 20 6 14 p20_6_3 b20_6_3 = true := by decide +kernel


def p20_6_1 : Plan := .split p20_6_2 p20_6_3

theorem h20_6_1 : Box.replay (testDisk 30) 20 6 14 p20_6_1 b20_6_1 = true := by
  unfold p20_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h20_6_2, h20_6_3⟩


theorem ok20_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 20 6 (20-6) plan = true :=
  ⟨p20_6_1, h20_6_1⟩

end Borcea.DataRank.Replay
