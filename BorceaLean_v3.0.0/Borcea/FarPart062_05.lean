import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_2437 : Plan := (.split (.leaf (.split (.split (.leaf 376423517) (.leaf 490002892)) (.leaf 562250554))) (.leaf (.split (.leaf 479405692) (.leaf 625049044))))

theorem h6_2_2437 : Box.replay (testDisk 30) 6 2 4 p6_2_2437 b6_2_2437 = true := by decide +kernel


def p6_2_1219 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 306958413) (.leaf 353130182)) (.leaf 390069698)) (.leaf 449142931)) (.leaf 534728447))) (.leaf (.split (.split (.leaf 384280304) (.leaf 504450536)) (.leaf 578625544)))) (.split (.leaf (.split (.split (.leaf 324925200) (.leaf 458867093)) (.leaf 539512172))) (.leaf (.split (.leaf 458930634) (.leaf 613559056)))))

theorem h6_2_1219 : Box.replay (testDisk 30) 6 2 4 p6_2_1219 b6_2_1219 = true := by decide +kernel


def p6_2_305 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 298639900) (.leaf 496774416))) (.leaf (.split (.leaf 316730375) (.leaf 519858146)))) (.split (.leaf (.split (.leaf 294261212) (.leaf 493577811))) (.leaf (.leaf 417767434)))) (.split (.leaf (.split (.split (.split (.split (.leaf 275984616) (.leaf 320924814)) (.leaf 356465003)) (.leaf 416505928)) (.leaf 501623367))) (.split (.leaf (.leaf 286674472)) (.leaf (.leaf 383916227))))) (.leaf (.split (.split (.split (.leaf 388630619) (.leaf 454773168)) (.leaf 504568599)) (.leaf 577145243))))

theorem h6_2_305 : Box.replay (testDisk 30) 6 2 4 p6_2_305 b6_2_305 = true := by decide +kernel


def p6_2_612 : Plan := (.leaf (.split (.split (.leaf 298805904) (.leaf 431346840)) (.leaf 514327851)))

theorem h6_2_612 : Box.replay (testDisk 30) 6 2 4 p6_2_612 b6_2_612 = true := by decide +kernel

def p6_2_1226 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 301768052) (.leaf 385100133)) (.leaf 446894308)) (.leaf 531513536))) (.leaf (.split (.split (.split (.leaf 334966336) (.leaf 414906312)) (.leaf 474132977)) (.leaf 556720632)))) (.split (.leaf (.split (.split (.leaf 302694304) (.leaf 445281868)) (.leaf 528507336))) (.leaf (.split (.leaf 434429117) (.leaf 599751300)))))

theorem h6_2_1226 : Box.replay (testDisk 30) 6 2 4 p6_2_1226 b6_2_1226 = true := by decide +kernel

def p6_2_1227 : Plan := (.split (.split (.leaf (.split (.split (.leaf 304497812) (.leaf 447902304)) (.leaf 531162226))) (.leaf (.split (.split (.split (.leaf 305397240) (.leaf 394654250)) (.leaf 457301946)) (.leaf 544858849)))) (.split (.leaf (.split (.split (.leaf 294963088) (.leaf 438994912)) (.leaf 525484256))) (.leaf (.split (.leaf 400785432) (.leaf 582854461)))))

theorem h6_2_1227 : Box.replay (testDisk 30) 6 2 4 p6_2_1227 b6_2_1227 = true := by decide +kernel


def p6_2_307 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 250350416) (.leaf 295835041)) (.leaf 334173168)) (.leaf 398228508)) (.leaf 489143795))) (.leaf (.split (.split (.leaf 253571792) (.leaf 398534272)) (.leaf 488031664)))) (.split (.leaf (.split (.split (.split (.leaf 353350785) (.leaf 426466546)) (.leaf 481889632)) (.leaf 559458896))) (.split (.leaf (.split (.split (.split (.leaf 325160654) (.leaf 404754606)) (.leaf 465432414)) (.leaf 547997784))) (.leaf (.split (.leaf 426314608) (.leaf 592166497))))))

theorem h6_2_307 : Box.replay (testDisk 30) 6 2 4 p6_2_307 b6_2_307 = true := by decide +kernel


def p6_2_154 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 484442250) (.leaf 579333498)) (.leaf 639592132))) (.leaf (.split (.leaf 540661696) (.leaf 681620608)))) (.split (.leaf (.split (.split (.leaf 464958316) (.leaf 567162352)) (.leaf 630852840))) (.leaf (.split (.leaf 537854385) (.leaf 683488148))))) (.leaf (.split (.leaf 526788641) (.leaf 662904712))))

theorem h6_2_154 : Box.replay (testDisk 30) 6 2 4 p6_2_154 b6_2_154 = true := by decide +kernel

def p6_2_155 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 435114016) (.leaf 500683256)) (.leaf 550655196)) (.split (.leaf 621164640) (.leaf 670310096)))) (.leaf (.split (.split (.split (.leaf 404432536) (.leaf 478111920)) (.leaf 532113984)) (.leaf 607007597)))) (.leaf (.split (.split (.leaf 533098448) (.leaf 626447768)) (.leaf 687694598)))) (.leaf (.split (.split (.leaf 499906016) (.leaf 594812502)) (.leaf 653980478))))

theorem h6_2_155 : Box.replay (testDisk 30) 6 2 4 p6_2_155 b6_2_155 = true := by decide +kernel



end Borcea.DataRank.Replay
