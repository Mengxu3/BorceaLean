import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_2339 : Plan := (.split (.leaf (.split (.split (.split (.leaf 388799020) (.leaf 450652495)) (.leaf 498038248)) (.leaf 569828695))) (.leaf (.split (.split (.split (.split (.leaf 369800845) (.leaf 405578236)) (.leaf 435113476)) (.leaf 486817080)) (.leaf 560850904))))

theorem h6_2_2339 : Box.replay (testDisk 30) 6 2 4 p6_2_2339 b6_2_2339 = true := by decide +kernel


def p6_2_1170 : Plan := (.leaf (.split (.split (.split (.leaf 303734792) (.leaf 375156104)) (.leaf 429598360)) (.leaf 509970394)))

theorem h6_2_1170 : Box.replay (testDisk 30) 6 2 4 p6_2_1170 b6_2_1170 = true := by decide +kernel

def p6_2_2342 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 323873813) (.leaf 397637728)) (.leaf 453254826)) (.leaf 532513645))) (.leaf (.split (.split (.leaf 372657864) (.leaf 488552191)) (.leaf 563599206)))) (.split (.leaf (.split (.split (.leaf 320651901) (.leaf 450240060)) (.leaf 530421328))) (.leaf (.split (.split (.split (.leaf 348705312) (.leaf 419982724)) (.leaf 474609514)) (.leaf 552128468)))))

theorem h6_2_2342 : Box.replay (testDisk 30) 6 2 4 p6_2_2342 b6_2_2342 = true := by decide +kernel

def p6_2_2343 : Plan := (.split (.split (.leaf (.split (.leaf 362462646) (.leaf 546724536))) (.leaf (.split (.leaf 450238626) (.leaf 599827888)))) (.split (.leaf (.split (.split (.leaf 337475817) (.leaf 459105194)) (.leaf 534609528))) (.leaf (.split (.leaf 438521309) (.leaf 593537393)))))

theorem h6_2_2343 : Box.replay (testDisk 30) 6 2 4 p6_2_2343 b6_2_2343 = true := by decide +kernel


def p6_2_293 : Plan := (.split (.split (.split (.split (.split (.leaf (.split (.leaf 316253234) (.leaf 503033923))) (.leaf (.leaf 392079621))) (.leaf (.split (.split (.split (.leaf 297859020) (.leaf 369363066)) (.leaf 424313696)) (.leaf 505373696)))) (.leaf (.split (.leaf 346601037) (.leaf 527429192)))) (.leaf (.split (.split (.leaf 426358790) (.leaf 521600000)) (.leaf 586383486)))) (.split (.leaf (.split (.split (.split (.leaf 287185537) (.leaf 360811324)) (.leaf 416970468)) (.leaf 498925376))) (.leaf (.split (.split (.leaf 400013457) (.leaf 503345484)) (.leaf 571977613)))))

theorem h6_2_293 : Box.replay (testDisk 30) 6 2 4 p6_2_293 b6_2_293 = true := by decide +kernel


def p6_2_588 : Plan := (.split (.leaf (.split (.split (.split (.leaf 440808516) (.leaf 498533528)) (.leaf 544050066)) (.split (.leaf 609273260) (.leaf 656039496)))) (.leaf (.split (.split (.leaf 512026625) (.leaf 601848840)) (.split (.leaf 657845871) (.leaf 705326892)))))

theorem h6_2_588 : Box.replay (testDisk 30) 6 2 4 p6_2_588 b6_2_588 = true := by decide +kernel

def p6_2_589 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 431082778) (.leaf 463723321)) (.leaf 491811386)) (.leaf 539295181)) (.split (.leaf 607243821) (.leaf 654528014)))) (.leaf (.split (.split (.leaf 483086272) (.leaf 573866542)) (.leaf 631760080)))) (.leaf (.split (.split (.leaf 510662168) (.leaf 601761432)) (.split (.leaf 659479570) (.leaf 708252912)))))

theorem h6_2_589 : Box.replay (testDisk 30) 6 2 4 p6_2_589 b6_2_589 = true := by decide +kernel


def p6_2_295 : Plan := (.leaf (.split (.split (.leaf 496631608) (.leaf 581977472)) (.leaf 639151359)))

theorem h6_2_295 : Box.replay (testDisk 30) 6 2 4 p6_2_295 b6_2_295 = true := by decide +kernel


def p6_2_37 : Plan := (.split (.leaf (.split (.split (.split (.leaf 388464456) (.leaf 441696768)) (.leaf 484594708)) (.leaf 551056628))) (.split (.split (.leaf (.split (.split (.leaf 397657692) (.leaf 497327238)) (.leaf 563753088))) (.split (.leaf (.leaf 383241560)) (.leaf (.leaf 499435296)))) (.leaf (.leaf 479104660))))

theorem h6_2_37 : Box.replay (testDisk 30) 6 2 4 p6_2_37 b6_2_37 = true := by decide +kernel


def p6_2_608 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 320568545) (.leaf 393869380)) (.leaf 448234569)) (.leaf 526051033))) (.leaf (.split (.split (.split (.split (.leaf 298639900) (.leaf 340782561)) (.leaf 373993917)) (.leaf 431364341)) (.leaf 514853861)))) (.leaf (.split (.split (.split (.leaf 296049264) (.leaf 373044745)) (.leaf 430723816)) (.leaf 514645481))))

theorem h6_2_608 : Box.replay (testDisk 30) 6 2 4 p6_2_608 b6_2_608 = true := by decide +kernel

def p6_2_2436 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 332375678) (.leaf 459288516)) (.leaf 539512172))) (.leaf (.split (.leaf 393160916) (.leaf 572988573)))) (.leaf (.split (.split (.leaf 356714160) (.leaf 479421528)) (.leaf 554705243)))) (.leaf (.split (.split (.split (.split (.leaf 315255896) (.leaf 360314752)) (.leaf 396205061)) (.leaf 454431280)) (.leaf 538655200)))) (.leaf (.split (.split (.leaf 418722907) (.leaf 528145250)) (.leaf 595972192))))

theorem h6_2_2436 : Box.replay (testDisk 30) 6 2 4 p6_2_2436 b6_2_2436 = true := by decide +kernel


end Borcea.DataRank.Replay
