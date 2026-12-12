import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b30_2_1 : Box := Box.initial 30 2


def p30_2_1 : Plan := (.split (.split (.leaf (.leaf 593840416)) (.leaf (.leaf 499131466))) (.split (.leaf (.leaf 391298456)) (.leaf (.leaf 335262658))))

theorem h30_2_1 : Box.replay (testDisk 30) 30 2 28 p30_2_1 b30_2_1 = true := by decide +kernel


theorem ok30_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 2 (30-2) plan = true :=
  ⟨p30_2_1, h30_2_1⟩
def b30_3_1 : Box := Box.initial 30 3


def p30_3_1 : Plan := (.split (.split (.leaf (.leaf 516826538)) (.leaf (.split (.split (.leaf 459551309) (.leaf 561416654)) (.split (.leaf 619119912) (.leaf 665949140))))) (.split (.leaf (.split (.leaf 270523622) (.leaf 467531952))) (.leaf (.leaf 427453881))))

theorem h30_3_1 : Box.replay (testDisk 30) 30 3 27 p30_3_1 b30_3_1 = true := by decide +kernel


theorem ok30_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 3 (30-3) plan = true :=
  ⟨p30_3_1, h30_3_1⟩
def b30_4_1 : Box := Box.initial 30 4


def p30_4_1 : Plan := (.split (.split (.leaf (.leaf 445446955)) (.split (.leaf (.leaf 193161512)) (.leaf (.leaf 442331334)))) (.split (.leaf (.leaf 436737980)) (.leaf (.leaf 571288165))))

theorem h30_4_1 : Box.replay (testDisk 30) 30 4 26 p30_4_1 b30_4_1 = true := by decide +kernel


theorem ok30_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 4 (30-4) plan = true :=
  ⟨p30_4_1, h30_4_1⟩
def b30_5_1 : Box := Box.initial 30 5


def p30_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 493208047)) (.split (.leaf (.leaf 502225232)) (.split (.leaf (.leaf 428032926)) (.leaf (.leaf 380235284))))) (.split (.split (.leaf (.leaf 274180928)) (.leaf (.leaf 291010400))) (.leaf (.leaf 229299889)))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 391800192) (.leaf 469562804)) (.leaf 500073492)) (.leaf 523930142)) (.split (.leaf 567363648) (.leaf 606003220)))) (.leaf (.leaf 340938222))) (.leaf (.split (.leaf 459608621) (.leaf 620089038)))))

theorem h30_5_1 : Box.replay (testDisk 30) 30 5 25 p30_5_1 b30_5_1 = true := by decide +kernel


theorem ok30_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 5 (30-5) plan = true :=
  ⟨p30_5_1, h30_5_1⟩
def b30_6_1 : Box := Box.initial 30 6

def b30_6_2 : Box := (b30_6_1.contract 30 6).bisect.1

def b30_6_4 : Box := (b30_6_2.contract 30 6).bisect.1


def p30_6_4 : Plan := (.split (.leaf (.leaf 371998744)) (.split (.split (.split (.leaf (.leaf 492587072)) (.split (.split (.leaf (.split (.split (.leaf 403451088) (.leaf 507621064)) (.leaf 536709854))) (.leaf (.split (.leaf 345884512) (.leaf 529694836)))) (.leaf (.leaf 489348384)))) (.split (.leaf (.leaf 438422436)) (.leaf (.split (.split (.split (.split (.leaf 188454512) (.leaf 273590816)) (.leaf 348116288)) (.leaf 467716226)) (.leaf 514223334))))) (.split (.leaf (.leaf 496222940)) (.leaf (.split (.split (.leaf 280970702) (.leaf 481972368)) (.leaf 512313696))))))

theorem h30_6_4 : Box.replay (testDisk 30) 30 6 24 p30_6_4 b30_6_4 = true := by decide +kernel

def b30_6_5 : Box := (b30_6_2.contract 30 6).bisect.2


def p30_6_5 : Plan := (.split (.split (.leaf (.leaf 151843235)) (.leaf (.leaf 188256981))) (.split (.leaf (.leaf 488165208)) (.leaf (.leaf 214848942))))

theorem h30_6_5 : Box.replay (testDisk 30) 30 6 24 p30_6_5 b30_6_5 = true := by decide +kernel


def p30_6_2 : Plan := .split p30_6_4 p30_6_5

theorem h30_6_2 : Box.replay (testDisk 30) 30 6 24 p30_6_2 b30_6_2 = true := by
  unfold p30_6_2
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h30_6_4, h30_6_5⟩

def b30_6_3 : Box := (b30_6_1.contract 30 6).bisect.2

def b30_6_6 : Box := (b30_6_3.contract 30 6).bisect.1


def p30_6_6 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.leaf 361313358) (.leaf 540287770))) (.leaf (.split (.leaf 344603753) (.leaf 547447521)))) (.leaf (.leaf 457889810))) (.leaf (.split (.split (.leaf 222956987) (.leaf 497914818)) (.leaf 534672538)))) (.split (.leaf (.split (.split (.split (.leaf 290837162) (.leaf 490290688)) (.leaf 515040818)) (.leaf 560473498))) (.leaf (.split (.leaf 354823424) (.leaf 558579500))))) (.split (.split (.leaf (.leaf 442078380)) (.leaf (.leaf 327435616))) (.split (.leaf (.leaf 258208832)) (.leaf (.leaf 302617116)))))

theorem h30_6_6 : Box.replay (testDisk 30) 30 6 24 p30_6_6 b30_6_6 = true := by decide +kernel

def b30_6_7 : Box := (b30_6_3.contract 30 6).bisect.2


def p30_6_7 : Plan := (.split (.leaf (.split (.split (.leaf 287958864) (.leaf 523417856)) (.leaf 575599424))) (.split (.leaf (.leaf 335957240)) (.leaf (.leaf 370647096))))

theorem h30_6_7 : Box.replay (testDisk 30) 30 6 24 p30_6_7 b30_6_7 = true := by decide +kernel


def p30_6_3 : Plan := .split p30_6_6 p30_6_7

theorem h30_6_3 : Box.replay (testDisk 30) 30 6 24 p30_6_3 b30_6_3 = true := by
  unfold p30_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h30_6_6, h30_6_7⟩


def p30_6_1 : Plan := .split p30_6_2 p30_6_3

theorem h30_6_1 : Box.replay (testDisk 30) 30 6 24 p30_6_1 b30_6_1 = true := by
  unfold p30_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h30_6_2, h30_6_3⟩


theorem ok30_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 6 (30-6) plan = true :=
  ⟨p30_6_1, h30_6_1⟩
def b30_7_1 : Box := Box.initial 30 7

def b30_7_2 : Box := (b30_7_1.contract 30 7).bisect.1


def p30_7_2 : Plan := (.split (.split (.split (.leaf (.leaf 333322208)) (.leaf (.leaf 166900651))) (.split (.split (.leaf (.leaf 370378748)) (.leaf (.leaf 475757055))) (.leaf (.split (.split (.leaf 364386348) (.leaf 484590312)) (.leaf 497554080))))) (.split (.leaf (.leaf 83385137)) (.split (.leaf (.leaf 410512750)) (.leaf (.leaf 227249626)))))

theorem h30_7_2 : Box.replay (testDisk 30) 30 7 23 p30_7_2 b30_7_2 = true := by decide +kernel

def b30_7_3 : Box := (b30_7_1.contract 30 7).bisect.2

def b30_7_6 : Box := (b30_7_3.contract 30 7).bisect.1


def p30_7_6 : Plan := (.split (.split (.leaf (.leaf 460048768)) (.split (.leaf (.leaf 418999124)) (.leaf (.leaf 469799596)))) (.split (.leaf (.leaf 376452856)) (.split (.leaf (.split (.split (.leaf 215271866) (.leaf 479690368)) (.leaf 508987434))) (.leaf (.leaf 232082288)))))

theorem h30_7_6 : Box.replay (testDisk 30) 30 7 23 p30_7_6 b30_7_6 = true := by decide +kernel

def b30_7_7 : Box := (b30_7_3.contract 30 7).bisect.2


def p30_7_7 : Plan := (.split (.split (.split (.split (.leaf (.leaf 488616512)) (.leaf (.split (.split (.leaf 152615018) (.leaf 484823916)) (.leaf 513741717)))) (.leaf (.leaf 505632004))) (.split (.split (.leaf (.split (.split (.split (.leaf 147324460) (.leaf 323299829)) (.leaf 461333704)) (.leaf 509517960))) (.leaf (.leaf 171235113))) (.split (.leaf (.split (.leaf 150450742) (.leaf 515851162))) (.leaf (.split (.leaf 147607638) (.leaf 512908160)))))) (.split (.split (.leaf (.leaf 521792228)) (.leaf (.split (.leaf 142720849) (.leaf 517369987)))) (.leaf (.leaf 537427956))))

theorem h30_7_7 : Box.replay (testDisk 30) 30 7 23 p30_7_7 b30_7_7 = true := by decide +kernel


def p30_7_3 : Plan := .split p30_7_6 p30_7_7

theorem h30_7_3 : Box.replay (testDisk 30) 30 7 23 p30_7_3 b30_7_3 = true := by
  unfold p30_7_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h30_7_6, h30_7_7⟩


def p30_7_1 : Plan := .split p30_7_2 p30_7_3

theorem h30_7_1 : Box.replay (testDisk 30) 30 7 23 p30_7_1 b30_7_1 = true := by
  unfold p30_7_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h30_7_2, h30_7_3⟩


theorem ok30_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 30 7 (30-7) plan = true :=
  ⟨p30_7_1, h30_7_1⟩
def b31_2_1 : Box := Box.initial 31 2


def p31_2_1 : Plan := (.split (.split (.leaf (.leaf 596314158)) (.leaf (.leaf 503016064))) (.split (.leaf (.leaf 396419472)) (.leaf (.leaf 339493378))))

theorem h31_2_1 : Box.replay (testDisk 30) 31 2 29 p31_2_1 b31_2_1 = true := by decide +kernel


theorem ok31_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 2 (31-2) plan = true :=
  ⟨p31_2_1, h31_2_1⟩
def b31_3_1 : Box := Box.initial 31 3


def p31_3_1 : Plan := (.split (.split (.leaf (.leaf 521557776)) (.leaf (.split (.leaf 470614216) (.leaf 621046435)))) (.split (.leaf (.split (.leaf 287854390) (.leaf 476132828))) (.leaf (.leaf 432777592))))

theorem h31_3_1 : Box.replay (testDisk 30) 31 3 28 p31_3_1 b31_3_1 = true := by decide +kernel


theorem ok31_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 3 (31-3) plan = true :=
  ⟨p31_3_1, h31_3_1⟩
def b31_4_1 : Box := Box.initial 31 4


def p31_4_1 : Plan := (.split (.split (.leaf (.leaf 464354784)) (.split (.leaf (.leaf 220448520)) (.leaf (.leaf 460880094)))) (.split (.leaf (.leaf 456216676)) (.leaf (.leaf 575885316))))

theorem h31_4_1 : Box.replay (testDisk 30) 31 4 27 p31_4_1 b31_4_1 = true := by decide +kernel


theorem ok31_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 4 (31-4) plan = true :=
  ⟨p31_4_1, h31_4_1⟩
def b31_5_1 : Box := Box.initial 31 5


def p31_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 497948215)) (.split (.leaf (.leaf 507106913)) (.leaf (.split (.split (.split (.split (.leaf 284664850) (.leaf 341030402)) (.leaf 391380800)) (.leaf 476288208)) (.leaf 516592394))))) (.split (.split (.leaf (.leaf 301095798)) (.leaf (.leaf 323819840))) (.leaf (.leaf 272320736)))) (.split (.split (.leaf (.split (.split (.leaf 421096418) (.leaf 527497630)) (.split (.leaf 569409344) (.leaf 606507781)))) (.leaf (.leaf 381283863))) (.leaf (.leaf 491663440))))

theorem h31_5_1 : Box.replay (testDisk 30) 31 5 26 p31_5_1 b31_5_1 = true := by decide +kernel


theorem ok31_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 5 (31-5) plan = true :=
  ⟨p31_5_1, h31_5_1⟩
def b31_6_1 : Box := Box.initial 31 6

def b31_6_2 : Box := (b31_6_1.contract 31 6).bisect.1


def p31_6_2 : Plan := (.split (.split (.leaf (.leaf 404953380)) (.split (.split (.split (.leaf (.leaf 500034594)) (.split (.split (.leaf (.split (.leaf 439711740) (.leaf 539414793))) (.leaf (.leaf 388752146))) (.leaf (.leaf 495074623)))) (.split (.leaf (.leaf 468411192)) (.leaf (.leaf 248862400)))) (.leaf (.split (.leaf 315713008) (.leaf 515719920))))) (.split (.split (.leaf (.leaf 203965728)) (.leaf (.leaf 239660126))) (.split (.leaf (.leaf 493875592)) (.leaf (.leaf 292704224)))))

theorem h31_6_2 : Box.replay (testDisk 30) 31 6 25 p31_6_2 b31_6_2 = true := by decide +kernel

def b31_6_3 : Box := (b31_6_1.contract 31 6).bisect.2

def b31_6_6 : Box := (b31_6_3.contract 31 6).bisect.1


def p31_6_6 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 333948844) (.leaf 488965299)) (.leaf 507790312)) (.leaf 543200024))) (.leaf (.leaf 280648942))) (.split (.leaf (.split (.leaf 348193844) (.leaf 562686670))) (.leaf (.leaf 401137856)))) (.split (.leaf (.split (.split (.leaf 376272503) (.leaf 514135906)) (.leaf 550435288))) (.leaf (.split (.split (.split (.split (.leaf 173817450) (.leaf 279742202)) (.leaf 368343846)) (.leaf 492780892)) (.leaf 528422469)))))

theorem h31_6_6 : Box.replay (testDisk 30) 31 6 25 p31_6_6 b31_6_6 = true := by decide +kernel

def b31_6_7 : Box := (b31_6_3.contract 31 6).bisect.2


def p31_6_7 : Plan := (.split (.leaf (.leaf 346442747)) (.leaf (.split (.split (.split (.leaf 256198387) (.leaf 487147082)) (.leaf 516487260)) (.leaf 565095352))))

theorem h31_6_7 : Box.replay (testDisk 30) 31 6 25 p31_6_7 b31_6_7 = true := by decide +kernel


def p31_6_3 : Plan := .split p31_6_6 p31_6_7

theorem h31_6_3 : Box.replay (testDisk 30) 31 6 25 p31_6_3 b31_6_3 = true := by
  unfold p31_6_3
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h31_6_6, h31_6_7⟩


def p31_6_1 : Plan := .split p31_6_2 p31_6_3

theorem h31_6_1 : Box.replay (testDisk 30) 31 6 25 p31_6_1 b31_6_1 = true := by
  unfold p31_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h31_6_2, h31_6_3⟩


theorem ok31_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 6 (31-6) plan = true :=
  ⟨p31_6_1, h31_6_1⟩
def b31_7_1 : Box := Box.initial 31 7


def p31_7_1 : Plan := (.split (.split (.split (.leaf (.leaf 161837563)) (.split (.split (.leaf (.leaf 414560960)) (.leaf (.leaf 488233912))) (.leaf (.leaf 408155797)))) (.split (.leaf (.leaf 151571140)) (.leaf (.leaf 269647199)))) (.split (.split (.split (.leaf (.leaf 486080738)) (.leaf (.leaf 360776586))) (.split (.leaf (.leaf 417480020)) (.leaf (.leaf 291181614)))) (.split (.split (.split (.leaf (.leaf 259745777)) (.leaf (.leaf 516254866))) (.split (.leaf (.leaf 288968307)) (.leaf (.leaf 179092922)))) (.split (.leaf (.leaf 173768936)) (.leaf (.leaf 547026423))))))

theorem h31_7_1 : Box.replay (testDisk 30) 31 7 24 p31_7_1 b31_7_1 = true := by decide +kernel


theorem ok31_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 31 7 (31-7) plan = true :=
  ⟨p31_7_1, h31_7_1⟩
def b32_2_1 : Box := Box.initial 32 2


def p32_2_1 : Plan := (.split (.split (.leaf (.leaf 598283845)) (.leaf (.leaf 507048474))) (.split (.leaf (.leaf 400755631)) (.leaf (.leaf 343452481))))

theorem h32_2_1 : Box.replay (testDisk 30) 32 2 30 p32_2_1 b32_2_1 = true := by decide +kernel


theorem ok32_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 2 (32-2) plan = true :=
  ⟨p32_2_1, h32_2_1⟩
def b32_3_1 : Box := Box.initial 32 3


def p32_3_1 : Plan := (.split (.split (.leaf (.leaf 525994348)) (.leaf (.split (.leaf 481463912) (.leaf 622854716)))) (.split (.leaf (.leaf 304697600)) (.leaf (.leaf 436387801))))

theorem h32_3_1 : Box.replay (testDisk 30) 32 3 29 p32_3_1 b32_3_1 = true := by decide +kernel


theorem ok32_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 3 (32-3) plan = true :=
  ⟨p32_3_1, h32_3_1⟩
def b32_4_1 : Box := Box.initial 32 4


def p32_4_1 : Plan := (.split (.split (.leaf (.leaf 481509564)) (.split (.leaf (.leaf 245411492)) (.leaf (.leaf 476679040)))) (.split (.leaf (.leaf 473891736)) (.leaf (.leaf 579881700))))

theorem h32_4_1 : Box.replay (testDisk 30) 32 4 28 p32_4_1 b32_4_1 = true := by decide +kernel


theorem ok32_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 4 (32-4) plan = true :=
  ⟨p32_4_1, h32_4_1⟩
def b32_5_1 : Box := Box.initial 32 5


def p32_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 502417207)) (.leaf (.split (.split (.split (.split (.leaf 284241710) (.leaf 337707246)) (.leaf 387630824)) (.leaf 470069214)) (.leaf 515210476)))) (.split (.split (.leaf (.leaf 326496048)) (.leaf (.leaf 353147606))) (.leaf (.leaf 311272412)))) (.split (.split (.leaf (.split (.leaf 445548921) (.leaf 570985600))) (.leaf (.leaf 415290766))) (.leaf (.leaf 503034432))))

theorem h32_5_1 : Box.replay (testDisk 30) 32 5 27 p32_5_1 b32_5_1 = true := by decide +kernel


theorem ok32_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 5 (32-5) plan = true :=
  ⟨p32_5_1, h32_5_1⟩
def b32_6_1 : Box := Box.initial 32 6

def b32_6_2 : Box := (b32_6_1.contract 32 6).bisect.1


def p32_6_2 : Plan := (.split (.split (.leaf (.leaf 434565092)) (.split (.split (.split (.leaf (.leaf 506735976)) (.split (.split (.leaf (.leaf 469390493)) (.leaf (.leaf 424059938))) (.leaf (.leaf 500157194)))) (.split (.leaf (.leaf 490195575)) (.leaf (.leaf 315371658)))) (.leaf (.leaf 358676968)))) (.split (.split (.leaf (.leaf 247234192)) (.leaf (.leaf 282809037))) (.leaf (.leaf 254472540))))

theorem h32_6_2 : Box.replay (testDisk 30) 32 6 26 p32_6_2 b32_6_2 = true := by decide +kernel

def b32_6_3 : Box := (b32_6_1.contract 32 6).bisect.2


def p32_6_3 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 376566814) (.leaf 545612108))) (.leaf (.leaf 332158188))) (.leaf (.split (.split (.leaf 320404080) (.leaf 514939504)) (.leaf 556349612)))) (.split (.leaf (.split (.leaf 418994473) (.leaf 553479040))) (.leaf (.split (.leaf 234245152) (.leaf 532026454))))) (.split (.leaf (.leaf 397276616)) (.leaf (.split (.leaf 315429708) (.leaf 567811446)))))

theorem h32_6_3 : Box.replay (testDisk 30) 32 6 26 p32_6_3 b32_6_3 = true := by decide +kernel


def p32_6_1 : Plan := .split p32_6_2 p32_6_3

theorem h32_6_1 : Box.replay (testDisk 30) 32 6 26 p32_6_1 b32_6_1 = true := by
  unfold p32_6_1
  rw [Box.replay, Bool.and_eq_true]
  exact ⟨h32_6_2, h32_6_3⟩


theorem ok32_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 6 (32-6) plan = true :=
  ⟨p32_6_1, h32_6_1⟩
def b32_7_1 : Box := Box.initial 32 7


def p32_7_1 : Plan := (.split (.split (.split (.leaf (.leaf 218043200)) (.split (.leaf (.leaf 434482670)) (.leaf (.leaf 447015788)))) (.split (.leaf (.leaf 211724124)) (.leaf (.leaf 320885488)))) (.split (.split (.leaf (.split (.split (.split (.leaf 342143360) (.leaf 456544038)) (.leaf 493757022)) (.leaf 515521916))) (.leaf (.leaf 346065678))) (.split (.split (.leaf (.leaf 203633035)) (.leaf (.leaf 252567666))) (.leaf (.leaf 192106230)))))

theorem h32_7_1 : Box.replay (testDisk 30) 32 7 25 p32_7_1 b32_7_1 = true := by decide +kernel


theorem ok32_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 32 7 (32-7) plan = true :=
  ⟨p32_7_1, h32_7_1⟩

end Borcea.DataRank.Replay
