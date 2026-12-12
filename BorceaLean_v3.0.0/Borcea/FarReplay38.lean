import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b36_2_1 : Box := Box.initial 36 2


def p36_2_1 : Plan := (.split (.split (.leaf (.leaf 605666754)) (.leaf (.leaf 519801761))) (.leaf (.split (.split (.leaf 196708818) (.leaf 298169186)) (.leaf 378998272))))

theorem h36_2_1 : Box.replay (testDisk 30) 36 2 34 p36_2_1 b36_2_1 = true := by decide +kernel


theorem ok36_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 2 (36-2) plan = true :=
  ⟨p36_2_1, h36_2_1⟩
def b36_3_1 : Box := Box.initial 36 3


def p36_3_1 : Plan := (.split (.split (.leaf (.leaf 540745256)) (.leaf (.leaf 510950137))) (.split (.leaf (.leaf 357615348)) (.leaf (.leaf 443349524))))

theorem h36_3_1 : Box.replay (testDisk 30) 36 3 33 p36_3_1 b36_3_1 = true := by decide +kernel


theorem ok36_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 3 (36-3) plan = true :=
  ⟨p36_3_1, h36_3_1⟩
def b36_4_1 : Box := Box.initial 36 4


def p36_4_1 : Plan := (.split (.split (.leaf (.leaf 515577638)) (.split (.leaf (.leaf 325514840)) (.leaf (.leaf 516798100)))) (.leaf (.split (.split (.split (.split (.leaf 412730578) (.leaf 476212194)) (.leaf 513607168)) (.leaf 541604076)) (.split (.split (.leaf 587103634) (.leaf 607802304)) (.split (.split (.leaf 627638363) (.leaf 637157644)) (.split (.leaf 646596640) (.leaf 655554824)))))))

theorem h36_4_1 : Box.replay (testDisk 30) 36 4 32 p36_4_1 b36_4_1 = true := by decide +kernel


theorem ok36_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 4 (36-4) plan = true :=
  ⟨p36_4_1, h36_4_1⟩
def b36_5_1 : Box := Box.initial 36 5


def p36_5_1 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 400781120) (.leaf 476716682)) (.leaf 503903641)) (.leaf 527798172))) (.split (.leaf (.leaf 227022000)) (.leaf (.leaf 425753030)))) (.split (.leaf (.split (.split (.split (.leaf 340031820) (.leaf 470519826)) (.leaf 509975153)) (.leaf 546214264))) (.leaf (.leaf 523993468))))

theorem h36_5_1 : Box.replay (testDisk 30) 36 5 31 p36_5_1 b36_5_1 = true := by decide +kernel


theorem ok36_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 5 (36-5) plan = true :=
  ⟨p36_5_1, h36_5_1⟩
def b36_6_1 : Box := Box.initial 36 6


def p36_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 496210464)) (.split (.split (.leaf (.leaf 465121048)) (.leaf (.leaf 435296804))) (.leaf (.leaf 498908580)))) (.split (.leaf (.leaf 278624241)) (.leaf (.leaf 495176022)))) (.split (.split (.split (.leaf (.leaf 401704762)) (.leaf (.leaf 475569662))) (.leaf (.leaf 413254120))) (.leaf (.split (.split (.leaf 322466696) (.leaf 525158752)) (.leaf 572079686)))))

theorem h36_6_1 : Box.replay (testDisk 30) 36 6 30 p36_6_1 b36_6_1 = true := by decide +kernel


theorem ok36_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 6 (36-6) plan = true :=
  ⟨p36_6_1, h36_6_1⟩
def b36_7_1 : Box := Box.initial 36 7


def p36_7_1 : Plan := (.split (.split (.leaf (.split (.leaf 345649408) (.leaf 493323756))) (.leaf (.leaf 355261121))) (.split (.leaf (.leaf 492338993)) (.leaf (.leaf 399090080))))

theorem h36_7_1 : Box.replay (testDisk 30) 36 7 29 p36_7_1 b36_7_1 = true := by decide +kernel


theorem ok36_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 36 7 (36-7) plan = true :=
  ⟨p36_7_1, h36_7_1⟩
def b37_2_1 : Box := Box.initial 37 2


def p37_2_1 : Plan := (.split (.split (.leaf (.leaf 607408417)) (.leaf (.leaf 522460160))) (.leaf (.split (.split (.leaf 201732352) (.leaf 301120313)) (.leaf 380903168))))

theorem h37_2_1 : Box.replay (testDisk 30) 37 2 35 p37_2_1 b37_2_1 = true := by decide +kernel


theorem ok37_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 2 (37-2) plan = true :=
  ⟨p37_2_1, h37_2_1⟩
def b37_3_1 : Box := Box.initial 37 3


def p37_3_1 : Plan := (.split (.split (.leaf (.leaf 543807907)) (.leaf (.leaf 514292019))) (.split (.leaf (.leaf 368654592)) (.leaf (.leaf 441823168))))

theorem h37_3_1 : Box.replay (testDisk 30) 37 3 34 p37_3_1 b37_3_1 = true := by decide +kernel


theorem ok37_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 3 (37-3) plan = true :=
  ⟨p37_3_1, h37_3_1⟩
def b37_4_1 : Box := Box.initial 37 4


def p37_4_1 : Plan := (.split (.split (.leaf (.leaf 519209175)) (.split (.leaf (.leaf 342227421)) (.leaf (.leaf 520150521)))) (.leaf (.split (.split (.split (.leaf 429537852) (.leaf 517307944)) (.leaf 544498966)) (.split (.leaf 588905468) (.split (.leaf 629095068) (.leaf 647565161))))))

theorem h37_4_1 : Box.replay (testDisk 30) 37 4 33 p37_4_1 b37_4_1 = true := by decide +kernel


theorem ok37_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 4 (37-4) plan = true :=
  ⟨p37_4_1, h37_4_1⟩
def b37_5_1 : Box := Box.initial 37 5


def p37_5_1 : Plan := (.split (.split (.leaf (.split (.leaf 424189828) (.leaf 530384338))) (.split (.leaf (.leaf 256876496)) (.leaf (.leaf 448046597)))) (.split (.leaf (.split (.split (.leaf 367158804) (.leaf 513249614)) (.leaf 548712970))) (.leaf (.leaf 528445509))))

theorem h37_5_1 : Box.replay (testDisk 30) 37 5 32 p37_5_1 b37_5_1 = true := by decide +kernel


theorem ok37_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 5 (37-5) plan = true :=
  ⟨p37_5_1, h37_5_1⟩
def b37_6_1 : Box := Box.initial 37 6


def p37_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 499599296)) (.split (.split (.leaf (.leaf 494767275)) (.leaf (.leaf 484756080))) (.leaf (.leaf 505009908)))) (.split (.leaf (.leaf 314603908)) (.leaf (.leaf 502231014)))) (.split (.split (.split (.leaf (.leaf 431732143)) (.leaf (.leaf 494452240))) (.leaf (.leaf 445898112))) (.leaf (.split (.leaf 366682308) (.leaf 574075328)))))

theorem h37_6_1 : Box.replay (testDisk 30) 37 6 31 p37_6_1 b37_6_1 = true := by decide +kernel


theorem ok37_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 6 (37-6) plan = true :=
  ⟨p37_6_1, h37_6_1⟩
def b37_7_1 : Box := Box.initial 37 7


def p37_7_1 : Plan := (.split (.split (.leaf (.leaf 382292550)) (.leaf (.leaf 393419407))) (.split (.leaf (.leaf 496195630)) (.leaf (.leaf 492925144))))

theorem h37_7_1 : Box.replay (testDisk 30) 37 7 30 p37_7_1 b37_7_1 = true := by decide +kernel


theorem ok37_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 37 7 (37-7) plan = true :=
  ⟨p37_7_1, h37_7_1⟩
def b38_2_1 : Box := Box.initial 38 2


def p38_2_1 : Plan := (.split (.split (.leaf (.leaf 608768364)) (.leaf (.leaf 524971907))) (.leaf (.split (.leaf 206034266) (.leaf 382703872))))

theorem h38_2_1 : Box.replay (testDisk 30) 38 2 36 p38_2_1 b38_2_1 = true := by decide +kernel


theorem ok38_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 2 (38-2) plan = true :=
  ⟨p38_2_1, h38_2_1⟩
def b38_3_1 : Box := Box.initial 38 3


def p38_3_1 : Plan := (.split (.split (.leaf (.leaf 546971882)) (.leaf (.leaf 517720738))) (.leaf (.split (.split (.leaf 206647605) (.leaf 318658047)) (.leaf 406382912))))

theorem h38_3_1 : Box.replay (testDisk 30) 38 3 35 p38_3_1 b38_3_1 = true := by decide +kernel


theorem ok38_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 3 (38-3) plan = true :=
  ⟨p38_3_1, h38_3_1⟩
def b38_4_1 : Box := Box.initial 38 4


def p38_4_1 : Plan := (.split (.split (.leaf (.leaf 522653448)) (.split (.leaf (.leaf 357742712)) (.leaf (.leaf 523112128)))) (.leaf (.split (.split (.leaf 446042708) (.leaf 546988731)) (.split (.leaf 590903741) (.leaf 630145448)))))

theorem h38_4_1 : Box.replay (testDisk 30) 38 4 34 p38_4_1 b38_4_1 = true := by decide +kernel


theorem ok38_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 4 (38-4) plan = true :=
  ⟨p38_4_1, h38_4_1⟩
def b38_5_1 : Box := Box.initial 38 5


def p38_5_1 : Plan := (.split (.split (.leaf (.split (.leaf 444063000) (.leaf 533146353))) (.split (.leaf (.leaf 282400519)) (.leaf (.leaf 467429400)))) (.split (.leaf (.split (.leaf 392000973) (.leaf 550762407))) (.leaf (.leaf 532380633))))

theorem h38_5_1 : Box.replay (testDisk 30) 38 5 33 p38_5_1 b38_5_1 = true := by decide +kernel


theorem ok38_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 5 (38-5) plan = true :=
  ⟨p38_5_1, h38_5_1⟩
def b38_6_1 : Box := Box.initial 38 6


def p38_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 502504572)) (.leaf (.split (.leaf 335912032) (.leaf 512267796)))) (.split (.leaf (.leaf 344772762)) (.leaf (.leaf 507437594)))) (.split (.split (.leaf (.split (.split (.split (.leaf 357978425) (.leaf 494213374)) (.leaf 511873504)) (.leaf 544662217))) (.leaf (.leaf 473518192))) (.leaf (.leaf 406395456))))

theorem h38_6_1 : Box.replay (testDisk 30) 38 6 32 p38_6_1 b38_6_1 = true := by decide +kernel


theorem ok38_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 6 (38-6) plan = true :=
  ⟨p38_6_1, h38_6_1⟩
def b38_7_1 : Box := Box.initial 38 7


def p38_7_1 : Plan := (.split (.leaf (.split (.leaf 269432318) (.leaf 452274757))) (.leaf (.leaf 423909250)))

theorem h38_7_1 : Box.replay (testDisk 30) 38 7 31 p38_7_1 b38_7_1 = true := by decide +kernel


theorem ok38_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 38 7 (38-7) plan = true :=
  ⟨p38_7_1, h38_7_1⟩

end Borcea.DataRank.Replay
