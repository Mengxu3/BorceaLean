import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b21_2_1 : Box := Box.initial 21 2


def p21_2_1 : Plan := (.split (.split (.leaf (.leaf 526297034)) (.leaf (.split (.split (.split (.leaf 394089064) (.leaf 481684016)) (.leaf 547337880)) (.split (.leaf 638673550) (.leaf 696856352))))) (.split (.leaf (.split (.split (.leaf 314010696) (.leaf 415477148)) (.leaf 492025779))) (.leaf (.leaf 281477760))))

theorem h21_2_1 : Box.replay (testDisk 30) 21 2 19 p21_2_1 b21_2_1 = true := by decide +kernel


theorem ok21_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 21 2 (21-2) plan = true :=
  ⟨p21_2_1, h21_2_1⟩
def b21_3_1 : Box := Box.initial 21 3


def p21_3_1 : Plan := (.split (.split (.leaf (.split (.split (.leaf 350996110) (.leaf 462328927)) (.leaf 522308572))) (.split (.split (.leaf (.leaf 494603104)) (.leaf (.leaf 571119912))) (.leaf (.leaf 496652049)))) (.split (.split (.leaf (.leaf 289062668)) (.leaf (.leaf 461822016))) (.leaf (.leaf 354856085))))

theorem h21_3_1 : Box.replay (testDisk 30) 21 3 18 p21_3_1 b21_3_1 = true := by decide +kernel


theorem ok21_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 21 3 (21-3) plan = true :=
  ⟨p21_3_1, h21_3_1⟩
def b21_4_1 : Box := Box.initial 21 4

def b21_4_2 : Box := (b21_4_1.contract 21 4).bisect.1


def p21_4_2 : Plan := (.split (.split (.leaf (.leaf 377833462)) (.split (.split (.split (.leaf (.leaf 501808304)) (.leaf (.split (.split (.leaf 360244278) (.leaf 508816773)) (.leaf 545531160)))) (.leaf (.leaf 528752522))) (.split (.split (.leaf (.leaf 399199155)) (.leaf (.split (.leaf 297289868) (.leaf 535988368)))) (.leaf (.leaf 379429456))))) (.split (.split (.leaf (.split (.leaf 177109469) (.leaf 324007832))) (.leaf (.leaf 230390584))) (.split (.leaf (.leaf 489466995)) (.leaf (.leaf 347259098)))))

theorem h21_4_2 : Box.replay (testDisk 30) 21 4 17 p21_4_2 b21_4_2 = true := by decide +kernel

def b21_4_3 : Box := (b21_4_1.contract 21 4).bisect.2

def b21_4_6 : Box := (b21_4_3.contract 21 4).bisect.1


def p21_4_6 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 446124472) (.leaf 540188849)) (.split (.leaf 586509136) (.leaf 628308112)))) (.leaf (.split (.leaf 388889470) (.leaf 576490128)))) (.leaf (.split (.split (.split (.split (.leaf 365927172) (.leaf 449466901)) (.leaf 505787976)) (.leaf 538583378)) (.split (.leaf 596105912) (.split (.leaf 645607644) (.leaf 668683767)))))) (.leaf (.split (.split (.leaf 450316750) (.leaf 547193286)) (.leaf 596459844)))) (.split (.leaf (.leaf 363686264)) (.leaf (.split (.split (.leaf 309911194) (.leaf 515584544)) (.leaf 564902042)))))

theorem h21_4_6 : Box.replay (testDisk 30) 21 4 17 p21_4_6 b21_4_6 = true := by decide +kernel

def b21_4_7 : Box := (b21_4_3.contract 21 4).bisect.2


def p21_4_7 : Plan := (.split (.leaf (.split (.split (.leaf 429987649) (.leaf 572953708)) (.split (.leaf 644019994) (.leaf 702936006)))) (.leaf (.split (.split (.leaf 406933116) (.leaf 561951538)) (.split (.leaf 629012926) (.leaf 684768752)))))

theorem h21_4_7 : Box.replay (testDisk 30) 21 4 17 p21_4_7 b21_4_7 = true := by decide +kernel


def p21_4_3 : Plan := .split p21_4_6 p21_4_7

theorem h21_4_3 : Box.replay (testDisk 30) 21 4 17 p21_4_3 b21_4_3 = true := by
  unfold p21_4_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_4_6, h21_4_7⟩


def p21_4_1 : Plan := .split p21_4_2 p21_4_3

theorem h21_4_1 : Box.replay (testDisk 30) 21 4 17 p21_4_1 b21_4_1 = true := by
  unfold p21_4_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_4_2, h21_4_3⟩


theorem ok21_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 21 4 (21-4) plan = true :=
  ⟨p21_4_1, h21_4_1⟩
def b21_5_1 : Box := Box.initial 21 5

def b21_5_2 : Box := (b21_5_1.contract 21 5).bisect.1


def p21_5_2 : Plan := (.split (.split (.leaf (.leaf 263119744)) (.split (.split (.split (.leaf (.leaf 433965732)) (.split (.leaf (.split (.leaf 442064046) (.leaf 523171360))) (.leaf (.leaf 455607128)))) (.leaf (.leaf 496723616))) (.split (.split (.leaf (.leaf 313955164)) (.leaf (.leaf 397372073))) (.leaf (.leaf 396348812))))) (.split (.split (.leaf (.split (.leaf 126780864) (.leaf 291263932))) (.leaf (.leaf 123735720))) (.leaf (.leaf 267944544))))

theorem h21_5_2 : Box.replay (testDisk 30) 21 5 16 p21_5_2 b21_5_2 = true := by decide +kernel

def b21_5_3 : Box := (b21_5_1.contract 21 5).bisect.2

def b21_5_6 : Box := (b21_5_3.contract 21 5).bisect.1

def b21_5_12 : Box := (b21_5_6.contract 21 5).bisect.1

def b21_5_24 : Box := (b21_5_12.contract 21 5).bisect.1

def b21_5_48 : Box := (b21_5_24.contract 21 5).bisect.1

def b21_5_96 : Box := (b21_5_48.contract 21 5).bisect.1

def b21_5_192 : Box := (b21_5_96.contract 21 5).bisect.1


def p21_5_192 : Plan := (.split (.leaf (.split (.split (.leaf 350597426) (.leaf 495859603)) (.leaf 527726368))) (.split (.split (.split (.leaf (.split (.leaf 339410838) (.leaf 537414157))) (.leaf (.split (.split (.leaf 294082160) (.leaf 498638000)) (.leaf 538493818)))) (.leaf (.split (.leaf 376632393) (.leaf 548917504)))) (.split (.leaf (.split (.split (.split (.split (.leaf 238171408) (.leaf 325199678)) (.leaf 399657408)) (.leaf 491272032)) (.leaf 531468080))) (.leaf (.split (.leaf 316938730) (.leaf 539813180))))))

theorem h21_5_192 : Box.replay (testDisk 30) 21 5 16 p21_5_192 b21_5_192 = true := by decide +kernel

def b21_5_193 : Box := (b21_5_96.contract 21 5).bisect.2


def p21_5_193 : Plan := (.leaf (.split (.split (.split (.leaf 343874276) (.leaf 467724373)) (.leaf 503764291)) (.leaf 540925860)))

theorem h21_5_193 : Box.replay (testDisk 30) 21 5 16 p21_5_193 b21_5_193 = true := by decide +kernel


def p21_5_96 : Plan := .split p21_5_192 p21_5_193

theorem h21_5_96 : Box.replay (testDisk 30) 21 5 16 p21_5_96 b21_5_96 = true := by
  unfold p21_5_96
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_192, h21_5_193⟩

def b21_5_97 : Box := (b21_5_48.contract 21 5).bisect.2


def p21_5_97 : Plan := (.split (.split (.leaf (.leaf 362227150)) (.leaf (.split (.split (.split (.leaf 209633832) (.leaf 375462744)) (.leaf 487533420)) (.leaf 527038888)))) (.leaf (.split (.split (.split (.leaf 256362932) (.leaf 393575702)) (.leaf 489280504)) (.leaf 525214394))))

theorem h21_5_97 : Box.replay (testDisk 30) 21 5 16 p21_5_97 b21_5_97 = true := by decide +kernel


def p21_5_48 : Plan := .split p21_5_96 p21_5_97

theorem h21_5_48 : Box.replay (testDisk 30) 21 5 16 p21_5_48 b21_5_48 = true := by
  unfold p21_5_48
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_96, h21_5_97⟩

def b21_5_49 : Box := (b21_5_24.contract 21 5).bisect.2

def b21_5_98 : Box := (b21_5_49.contract 21 5).bisect.1

def b21_5_196 : Box := (b21_5_98.contract 21 5).bisect.1

def b21_5_392 : Box := (b21_5_196.contract 21 5).bisect.1


def p21_5_392 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 271460252) (.leaf 498204291)) (.leaf 540555646))) (.leaf (.split (.split (.split (.leaf 253399985) (.leaf 429197024)) (.leaf 499388326)) (.leaf 543392857)))) (.leaf (.split (.split (.leaf 313720010) (.leaf 506150904)) (.leaf 548917504)))) (.split (.leaf (.split (.split (.split (.split (.leaf 224171166) (.leaf 326458988)) (.leaf 408663808)) (.leaf 495554454)) (.leaf 539961148))) (.leaf (.split (.split (.leaf 263119336) (.leaf 498886815)) (.leaf 541810386)))))

theorem h21_5_392 : Box.replay (testDisk 30) 21 5 16 p21_5_392 b21_5_392 = true := by decide +kernel

def b21_5_393 : Box := (b21_5_196.contract 21 5).bisect.2


def p21_5_393 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 257921724) (.leaf 502980090)) (.leaf 549197074))) (.leaf (.leaf 364520480))) (.leaf (.split (.split (.split (.leaf 259675548) (.leaf 440579257)) (.leaf 504326252)) (.leaf 550979520)))) (.leaf (.leaf 433905366)))

theorem h21_5_393 : Box.replay (testDisk 30) 21 5 16 p21_5_393 b21_5_393 = true := by decide +kernel


def p21_5_196 : Plan := .split p21_5_392 p21_5_393

theorem h21_5_196 : Box.replay (testDisk 30) 21 5 16 p21_5_196 b21_5_196 = true := by
  unfold p21_5_196
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_392, h21_5_393⟩

def b21_5_197 : Box := (b21_5_98.contract 21 5).bisect.2


def p21_5_197 : Plan := (.split (.leaf (.split (.split (.leaf 281427520) (.leaf 499838372)) (.leaf 540925860))) (.leaf (.split (.split (.split (.split (.leaf 240192760) (.leaf 338854976)) (.leaf 419959268)) (.leaf 499441588)) (.leaf 544950313))))

theorem h21_5_197 : Box.replay (testDisk 30) 21 5 16 p21_5_197 b21_5_197 = true := by decide +kernel


def p21_5_98 : Plan := .split p21_5_196 p21_5_197

theorem h21_5_98 : Box.replay (testDisk 30) 21 5 16 p21_5_98 b21_5_98 = true := by
  unfold p21_5_98
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_196, h21_5_197⟩

def b21_5_99 : Box := (b21_5_49.contract 21 5).bisect.2


def p21_5_99 : Plan := (.split (.leaf (.leaf 428492056)) (.split (.leaf (.split (.leaf 236896179) (.leaf 534604064))) (.leaf (.leaf 511260880))))

theorem h21_5_99 : Box.replay (testDisk 30) 21 5 16 p21_5_99 b21_5_99 = true := by decide +kernel


def p21_5_49 : Plan := .split p21_5_98 p21_5_99

theorem h21_5_49 : Box.replay (testDisk 30) 21 5 16 p21_5_49 b21_5_49 = true := by
  unfold p21_5_49
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_98, h21_5_99⟩


def p21_5_24 : Plan := .split p21_5_48 p21_5_49

theorem h21_5_24 : Box.replay (testDisk 30) 21 5 16 p21_5_24 b21_5_24 = true := by
  unfold p21_5_24
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_48, h21_5_49⟩

def b21_5_25 : Box := (b21_5_12.contract 21 5).bisect.2


def p21_5_25 : Plan := (.split (.split (.leaf (.split (.leaf 391104827) (.leaf 543151220))) (.leaf (.split (.leaf 327328797) (.leaf 528500296)))) (.split (.split (.split (.leaf (.split (.leaf 336207879) (.leaf 543151220))) (.leaf (.split (.split (.leaf 276718742) (.leaf 501041464)) (.leaf 543151220)))) (.leaf (.split (.leaf 329629288) (.leaf 545042776)))) (.split (.split (.leaf (.leaf 250671280)) (.leaf (.leaf 247487398))) (.leaf (.split (.split (.split (.leaf 199407104) (.leaf 365802330)) (.leaf 483290117)) (.leaf 527230975))))))

theorem h21_5_25 : Box.replay (testDisk 30) 21 5 16 p21_5_25 b21_5_25 = true := by decide +kernel


def p21_5_12 : Plan := .split p21_5_24 p21_5_25

theorem h21_5_12 : Box.replay (testDisk 30) 21 5 16 p21_5_12 b21_5_12 = true := by
  unfold p21_5_12
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_24, h21_5_25⟩

def b21_5_13 : Box := (b21_5_6.contract 21 5).bisect.2


def p21_5_13 : Plan := (.split (.split (.leaf (.leaf 507825682)) (.leaf (.leaf 263119336))) (.split (.leaf (.leaf 247487398)) (.split (.leaf (.leaf 542893600)) (.leaf (.split (.leaf 184363044) (.leaf 525073295))))))

theorem h21_5_13 : Box.replay (testDisk 30) 21 5 16 p21_5_13 b21_5_13 = true := by decide +kernel


def p21_5_6 : Plan := .split p21_5_12 p21_5_13

theorem h21_5_6 : Box.replay (testDisk 30) 21 5 16 p21_5_6 b21_5_6 = true := by
  unfold p21_5_6
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_12, h21_5_13⟩

def b21_5_7 : Box := (b21_5_3.contract 21 5).bisect.2

def b21_5_14 : Box := (b21_5_7.contract 21 5).bisect.1


def p21_5_14 : Plan := (.split (.leaf (.split (.leaf 412832736) (.leaf 589586798))) (.split (.leaf (.split (.split (.split (.split (.leaf 226217198) (.leaf 340850808)) (.leaf 429972576)) (.leaf 503684652)) (.leaf 553172030))) (.leaf (.leaf 515023805))))

theorem h21_5_14 : Box.replay (testDisk 30) 21 5 16 p21_5_14 b21_5_14 = true := by decide +kernel

def b21_5_15 : Box := (b21_5_7.contract 21 5).bisect.2


def p21_5_15 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 253579544) (.leaf 502847824)) (.leaf 548743865))) (.leaf (.split (.leaf 250410928) (.leaf 557608172)))) (.split (.leaf (.split (.leaf 273227554) (.leaf 545042776))) (.leaf (.split (.leaf 270738479) (.leaf 552749070))))) (.split (.leaf (.leaf 542893600)) (.leaf (.split (.split (.leaf 191173821) (.leaf 496054828)) (.leaf 542870432))))) (.split (.leaf (.leaf 542893600)) (.leaf (.split (.split (.split (.leaf 200416009) (.leaf 429881864)) (.leaf 507157072)) (.leaf 561204644)))))

theorem h21_5_15 : Box.replay (testDisk 30) 21 5 16 p21_5_15 b21_5_15 = true := by decide +kernel


def p21_5_7 : Plan := .split p21_5_14 p21_5_15

theorem h21_5_7 : Box.replay (testDisk 30) 21 5 16 p21_5_7 b21_5_7 = true := by
  unfold p21_5_7
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_14, h21_5_15⟩


def p21_5_3 : Plan := .split p21_5_6 p21_5_7

theorem h21_5_3 : Box.replay (testDisk 30) 21 5 16 p21_5_3 b21_5_3 = true := by
  unfold p21_5_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_6, h21_5_7⟩


def p21_5_1 : Plan := .split p21_5_2 p21_5_3

theorem h21_5_1 : Box.replay (testDisk 30) 21 5 16 p21_5_1 b21_5_1 = true := by
  unfold p21_5_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_5_2, h21_5_3⟩


theorem ok21_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 21 5 (21-5) plan = true :=
  ⟨p21_5_1, h21_5_1⟩
def b21_6_1 : Box := Box.initial 21 6

def b21_6_2 : Box := (b21_6_1.contract 21 6).bisect.1

def b21_6_4 : Box := (b21_6_2.contract 21 6).bisect.1


def p21_6_4 : Plan := (.split (.split (.split (.leaf (.leaf 79850264)) (.leaf (.leaf 127314824))) (.split (.leaf (.leaf 212402464)) (.leaf (.leaf 72496896)))) (.split (.split (.leaf (.leaf 227644860)) (.leaf (.leaf 287473646))) (.split (.leaf (.leaf 189524328)) (.leaf (.leaf 230891148)))))

theorem h21_6_4 : Box.replay (testDisk 30) 21 6 15 p21_6_4 b21_6_4 = true := by decide +kernel

def b21_6_5 : Box := (b21_6_2.contract 21 6).bisect.2


def p21_6_5 : Plan := (.split (.split (.leaf (.leaf 149828128)) (.split (.split (.leaf (.leaf 228625080)) (.split (.leaf (.leaf 146474400)) (.leaf (.leaf 184628275)))) (.split (.leaf (.leaf 260175974)) (.leaf (.split (.leaf 121492970) (.leaf 341992309)))))) (.split (.split (.split (.leaf (.leaf 56836573)) (.leaf (.leaf 103243228))) (.split (.leaf (.leaf 35808742)) (.split (.split (.leaf (.leaf 45228652)) (.leaf (.leaf 15604056))) (.leaf (.leaf 299471664))))) (.split (.leaf (.leaf 139824622)) (.split (.leaf (.leaf 101518597)) (.leaf (.leaf 357425044))))))

theorem h21_6_5 : Box.replay (testDisk 30) 21 6 15 p21_6_5 b21_6_5 = true := by decide +kernel


def p21_6_2 : Plan := .split p21_6_4 p21_6_5

theorem h21_6_2 : Box.replay (testDisk 30) 21 6 15 p21_6_2 b21_6_2 = true := by
  unfold p21_6_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_6_4, h21_6_5⟩

def b21_6_3 : Box := (b21_6_1.contract 21 6).bisect.2


def p21_6_3 : Plan := (.split (.split (.leaf (.leaf 284160634)) (.split (.leaf (.leaf 250617392)) (.leaf (.leaf 289348156)))) (.split (.split (.split (.split (.leaf (.leaf 220134216)) (.leaf (.leaf 252656544))) (.leaf (.split (.split (.split (.split (.leaf 209839664) (.leaf 254481504)) (.leaf 292120020)) (.leaf 362514757)) (.leaf 476565257)))) (.split (.leaf (.leaf 222985676)) (.leaf (.split (.split (.leaf 150113622) (.leaf 312704888)) (.leaf 439527482))))) (.split (.leaf (.leaf 294684753)) (.split (.leaf (.leaf 251478628)) (.leaf (.leaf 366346535))))))

theorem h21_6_3 : Box.replay (testDisk 30) 21 6 15 p21_6_3 b21_6_3 = true := by decide +kernel


def p21_6_1 : Plan := .split p21_6_2 p21_6_3

theorem h21_6_1 : Box.replay (testDisk 30) 21 6 15 p21_6_1 b21_6_1 = true := by
  unfold p21_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h21_6_2, h21_6_3⟩


theorem ok21_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 21 6 (21-6) plan = true :=
  ⟨p21_6_1, h21_6_1⟩

end Borcea.DataRank.Replay
