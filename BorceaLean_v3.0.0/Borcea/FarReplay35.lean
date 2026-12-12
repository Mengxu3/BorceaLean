import Borcea.FarEngine

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def b33_2_1 : Box := Box.initial 33 2


def p33_2_1 : Plan := (.split (.split (.leaf (.leaf 600469627)) (.leaf (.leaf 510440449))) (.split (.leaf (.leaf 404819503)) (.leaf (.leaf 347624360))))

theorem h33_2_1 : Box.replay (testDisk 30) 33 2 31 p33_2_1 b33_2_1 = true := by decide +kernel


theorem ok33_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 2 (33-2) plan = true :=
  ⟨p33_2_1, h33_2_1⟩
def b33_3_1 : Box := Box.initial 33 3


def p33_3_1 : Plan := (.split (.split (.leaf (.leaf 529864980)) (.leaf (.split (.leaf 490846182) (.leaf 624555646)))) (.split (.leaf (.leaf 319435307)) (.leaf (.leaf 439657829))))

theorem h33_3_1 : Box.replay (testDisk 30) 33 3 30 p33_3_1 b33_3_1 = true := by decide +kernel


theorem ok33_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 3 (33-3) plan = true :=
  ⟨p33_3_1, h33_3_1⟩
def b33_4_1 : Box := Box.initial 33 4


def p33_4_1 : Plan := (.split (.split (.leaf (.leaf 496102986)) (.split (.leaf (.leaf 268309632)) (.leaf (.leaf 490261000)))) (.split (.leaf (.leaf 489971856)) (.leaf (.leaf 583655766))))

theorem h33_4_1 : Box.replay (testDisk 30) 33 4 29 p33_4_1 b33_4_1 = true := by decide +kernel


theorem ok33_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 4 (33-4) plan = true :=
  ⟨p33_4_1, h33_4_1⟩
def b33_5_1 : Box := Box.initial 33 5


def p33_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 506636766)) (.leaf (.split (.leaf 318231798) (.leaf 518456656)))) (.split (.leaf (.leaf 129579008)) (.leaf (.leaf 344320641)))) (.split (.split (.leaf (.split (.leaf 466951792) (.leaf 572623202))) (.leaf (.leaf 444508704))) (.leaf (.leaf 508738328))))

theorem h33_5_1 : Box.replay (testDisk 30) 33 5 28 p33_5_1 b33_5_1 = true := by decide +kernel


theorem ok33_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 5 (33-5) plan = true :=
  ⟨p33_5_1, h33_5_1⟩
def b33_6_1 : Box := Box.initial 33 6


def p33_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 461253784)) (.split (.split (.split (.leaf (.leaf 513120676)) (.leaf (.split (.split (.leaf 361360810) (.leaf 500486918)) (.leaf 525990528)))) (.split (.leaf (.leaf 494498936)) (.leaf (.leaf 389508212)))) (.leaf (.leaf 399375898)))) (.split (.leaf (.leaf 155419373)) (.leaf (.leaf 335017848)))) (.split (.split (.split (.split (.leaf (.split (.leaf 414999941) (.leaf 548175578))) (.leaf (.leaf 377455808))) (.leaf (.split (.leaf 369378652) (.leaf 558842123)))) (.split (.leaf (.leaf 454677644)) (.leaf (.leaf 288417740)))) (.split (.leaf (.leaf 439723620)) (.leaf (.leaf 365561552)))))

theorem h33_6_1 : Box.replay (testDisk 30) 33 6 27 p33_6_1 b33_6_1 = true := by decide +kernel


theorem ok33_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 6 (33-6) plan = true :=
  ⟨p33_6_1, h33_6_1⟩
def b33_7_1 : Box := Box.initial 33 7


def p33_7_1 : Plan := (.split (.split (.split (.leaf (.leaf 263792332)) (.leaf (.leaf 394950708))) (.split (.leaf (.leaf 262063822)) (.leaf (.leaf 366590015)))) (.split (.leaf (.split (.leaf 374663687) (.leaf 509687054))) (.split (.leaf (.leaf 302260664)) (.leaf (.leaf 261722631)))))

theorem h33_7_1 : Box.replay (testDisk 30) 33 7 26 p33_7_1 b33_7_1 = true := by decide +kernel


theorem ok33_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 33 7 (33-7) plan = true :=
  ⟨p33_7_1, h33_7_1⟩
def b34_2_1 : Box := Box.initial 34 2


def p34_2_1 : Plan := (.split (.split (.leaf (.leaf 602197442)) (.leaf (.leaf 513625880))) (.split (.leaf (.leaf 409059184)) (.leaf (.leaf 350657649))))

theorem h34_2_1 : Box.replay (testDisk 30) 34 2 32 p34_2_1 b34_2_1 = true := by decide +kernel


theorem ok34_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 2 (34-2) plan = true :=
  ⟨p34_2_1, h34_2_1⟩
def b34_3_1 : Box := Box.initial 34 3


def p34_3_1 : Plan := (.split (.split (.leaf (.leaf 533798908)) (.leaf (.split (.leaf 500134429) (.leaf 626158718)))) (.split (.leaf (.leaf 333094816)) (.leaf (.leaf 441907335))))

theorem h34_3_1 : Box.replay (testDisk 30) 34 3 31 p34_3_1 b34_3_1 = true := by decide +kernel


theorem ok34_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 3 (34-3) plan = true :=
  ⟨p34_3_1, h34_3_1⟩
def b34_4_1 : Box := Box.initial 34 4


def p34_4_1 : Plan := (.split (.split (.leaf (.leaf 507634336)) (.split (.leaf (.leaf 289372668)) (.leaf (.leaf 503360902)))) (.split (.leaf (.leaf 503677730)) (.leaf (.leaf 587156275))))

theorem h34_4_1 : Box.replay (testDisk 30) 34 4 30 p34_4_1 b34_4_1 = true := by decide +kernel


theorem ok34_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 4 (34-4) plan = true :=
  ⟨p34_4_1, h34_4_1⟩
def b34_5_1 : Box := Box.initial 34 5


def p34_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 510629056)) (.leaf (.leaf 349033516))) (.split (.leaf (.leaf 163921496)) (.leaf (.leaf 374200324)))) (.split (.split (.leaf (.split (.leaf 486019652) (.leaf 574079172))) (.leaf (.leaf 470525080))) (.leaf (.leaf 514223484))))

theorem h34_5_1 : Box.replay (testDisk 30) 34 5 29 p34_5_1 b34_5_1 = true := by decide +kernel


theorem ok34_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 5 (34-5) plan = true :=
  ⟨p34_5_1, h34_5_1⟩
def b34_6_1 : Box := Box.initial 34 6


def p34_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 482988382)) (.split (.split (.leaf (.split (.split (.leaf 395116489) (.leaf 504142101)) (.leaf 528687219))) (.leaf (.split (.split (.leaf 304668714) (.leaf 491370820)) (.leaf 513437860)))) (.leaf (.leaf 444618100)))) (.split (.leaf (.leaf 202455372)) (.leaf (.leaf 402342696)))) (.split (.split (.split (.leaf (.split (.split (.leaf 328033821) (.leaf 504163402)) (.leaf 535439759))) (.leaf (.leaf 408242800))) (.leaf (.split (.split (.leaf 336204461) (.leaf 506464810)) (.leaf 538319950)))) (.split (.leaf (.leaf 475214892)) (.leaf (.leaf 409575389)))))

theorem h34_6_1 : Box.replay (testDisk 30) 34 6 28 p34_6_1 b34_6_1 = true := by decide +kernel


theorem ok34_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 6 (34-6) plan = true :=
  ⟨p34_6_1, h34_6_1⟩
def b34_7_1 : Box := Box.initial 34 7


def p34_7_1 : Plan := (.split (.split (.split (.leaf (.leaf 305138428)) (.leaf (.leaf 434508394))) (.leaf (.leaf 264419456))) (.split (.leaf (.leaf 455893856)) (.split (.leaf (.leaf 437765832)) (.leaf (.leaf 320113256)))))

theorem h34_7_1 : Box.replay (testDisk 30) 34 7 27 p34_7_1 b34_7_1 = true := by decide +kernel


theorem ok34_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 34 7 (34-7) plan = true :=
  ⟨p34_7_1, h34_7_1⟩
def b35_2_1 : Box := Box.initial 35 2


def p35_2_1 : Plan := (.split (.split (.leaf (.leaf 604139576)) (.leaf (.leaf 516625316))) (.leaf (.split (.split (.split (.leaf 191383930) (.leaf 246381952)) (.leaf 295044949)) (.leaf 376985472))))

theorem h35_2_1 : Box.replay (testDisk 30) 35 2 33 p35_2_1 b35_2_1 = true := by decide +kernel


theorem ok35_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 2 (35-2) plan = true :=
  ⟨p35_2_1, h35_2_1⟩
def b35_3_1 : Box := Box.initial 35 3


def p35_3_1 : Plan := (.split (.split (.leaf (.leaf 537229462)) (.leaf (.split (.leaf 507127936) (.leaf 627670720)))) (.split (.leaf (.leaf 345792096)) (.leaf (.leaf 443176339))))

theorem h35_3_1 : Box.replay (testDisk 30) 35 3 32 p35_3_1 b35_3_1 = true := by decide +kernel


theorem ok35_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 3 (35-3) plan = true :=
  ⟨p35_3_1, h35_3_1⟩
def b35_4_1 : Box := Box.initial 35 4


def p35_4_1 : Plan := (.split (.split (.leaf (.leaf 511717712)) (.split (.leaf (.leaf 308806728)) (.leaf (.leaf 513413466)))) (.split (.leaf (.leaf 509694560)) (.leaf (.leaf 590470488))))

theorem h35_4_1 : Box.replay (testDisk 30) 35 4 31 p35_4_1 b35_4_1 = true := by decide +kernel


theorem ok35_4 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 4 (35-4) plan = true :=
  ⟨p35_4_1, h35_4_1⟩
def b35_5_1 : Box := Box.initial 35 5


def p35_5_1 : Plan := (.split (.split (.split (.leaf (.leaf 514094064)) (.leaf (.leaf 375153494))) (.split (.leaf (.leaf 196824911)) (.leaf (.leaf 401336718)))) (.split (.split (.leaf (.leaf 495887408)) (.leaf (.leaf 493761064))) (.leaf (.leaf 519386192))))

theorem h35_5_1 : Box.replay (testDisk 30) 35 5 30 p35_5_1 b35_5_1 = true := by decide +kernel


theorem ok35_5 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 5 (35-5) plan = true :=
  ⟨p35_5_1, h35_5_1⟩
def b35_6_1 : Box := Box.initial 35 6


def p35_6_1 : Plan := (.split (.split (.split (.leaf (.leaf 492984280)) (.split (.split (.leaf (.split (.leaf 425613832) (.leaf 531228594))) (.leaf (.leaf 375820368))) (.leaf (.leaf 488897216)))) (.split (.leaf (.leaf 242321466)) (.leaf (.leaf 458011768)))) (.split (.split (.split (.leaf (.split (.leaf 365784560) (.leaf 537743560))) (.leaf (.leaf 444804670))) (.leaf (.split (.leaf 376986960) (.leaf 541404227)))) (.split (.leaf (.leaf 494578151)) (.leaf (.leaf 446594100)))))

theorem h35_6_1 : Box.replay (testDisk 30) 35 6 29 p35_6_1 b35_6_1 = true := by decide +kernel


theorem ok35_6 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 6 (35-6) plan = true :=
  ⟨p35_6_1, h35_6_1⟩
def b35_7_1 : Box := Box.initial 35 7


def p35_7_1 : Plan := (.split (.split (.split (.leaf (.leaf 346632604)) (.leaf (.leaf 472813239))) (.leaf (.leaf 312504008))) (.split (.leaf (.leaf 487360748)) (.leaf (.leaf 238622118))))

theorem h35_7_1 : Box.replay (testDisk 30) 35 7 28 p35_7_1 b35_7_1 = true := by decide +kernel


theorem ok35_7 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 35 7 (35-7) plan = true :=
  ⟨p35_7_1, h35_7_1⟩

end Borcea.DataRank.Replay
