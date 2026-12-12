import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_49155 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 405336898) (.leaf 460949479)) (.leaf 506428042)) (.leaf 574490560))) (.leaf (.split (.split (.split (.leaf 409411576) (.leaf 466032136)) (.leaf 511211990)) (.split (.leaf 578809225) (.leaf 627708988))))) (.leaf (.split (.split (.leaf 446057741) (.leaf 542488338)) (.leaf 606176204))))

theorem h7_2_49155 : Box.replay (testDisk 30) 7 2 5 p7_2_49155 b7_2_49155 = true := by decide +kernel


def p7_2_12289 : Plan := (.leaf (.split (.split (.leaf 445393235) (.leaf 543286934)) (.leaf 605999506)))

theorem h7_2_12289 : Box.replay (testDisk 30) 7 2 5 p7_2_12289 b7_2_12289 = true := by decide +kernel


def p7_2_6145 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 393671098) (.leaf 422841938)) (.leaf 449498354)) (.leaf 495176008)) (.leaf 564985000))) (.leaf (.split (.split (.split (.split (.leaf 403258442) (.leaf 433976504)) (.leaf 460919171)) (.leaf 506475924)) (.split (.leaf 575512558) (.leaf 623971346))))) (.leaf (.split (.split (.leaf 434993565) (.leaf 534914863)) (.leaf 599784812))))

theorem h7_2_6145 : Box.replay (testDisk 30) 7 2 5 p7_2_6145 b7_2_6145 = true := by decide +kernel


def p7_2_49168 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 410168748) (.leaf 440530672)) (.leaf 467169656)) (.leaf 513810528)) (.split (.leaf 581932776) (.leaf 630484505)))) (.leaf (.split (.split (.split (.split (.leaf 415513874) (.leaf 445709083)) (.leaf 472187855)) (.leaf 518543892)) (.split (.leaf 587050116) (.leaf 635087682))))) (.leaf (.split (.split (.split (.leaf 447506344) (.leaf 502715416)) (.leaf 546617742)) (.split (.leaf 610635478) (.leaf 656099304)))))

theorem h7_2_49168 : Box.replay (testDisk 30) 7 2 5 p7_2_49168 b7_2_49168 = true := by decide +kernel

def p7_2_49169 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 417549932) (.leaf 447563008)) (.leaf 474455357)) (.leaf 520046100)) (.split (.leaf 587408092) (.leaf 635377422)))) (.leaf (.split (.split (.leaf 448166548) (.leaf 546917314)) (.leaf 610250544))))

theorem h7_2_49169 : Box.replay (testDisk 30) 7 2 5 p7_2_49169 b7_2_49169 = true := by decide +kernel


def p7_2_24585 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 437729729) (.leaf 466629276)) (.leaf 492548200)) (.split (.leaf 536558492) (.leaf 572570656))) (.split (.leaf 602134112) (.split (.leaf 648417450) (.leaf 667163834))))) (.leaf (.split (.split (.split (.leaf 465263134) (.leaf 519172313)) (.leaf 561232750)) (.split (.leaf 623516360) (.leaf 667432603))))) (.leaf (.split (.split (.split (.leaf 459249364) (.leaf 510326146)) (.leaf 551857557)) (.split (.leaf 613741312) (.leaf 658030905)))))

theorem h7_2_24585 : Box.replay (testDisk 30) 7 2 5 p7_2_24585 b7_2_24585 = true := by decide +kernel


def p7_2_12293 : Plan := (.leaf (.split (.split (.split (.split (.leaf 439821878) (.leaf 471060811)) (.leaf 498557695)) (.leaf 544001908)) (.split (.leaf 610097324) (.split (.leaf 656496540) (.leaf 676074405)))))

theorem h7_2_12293 : Box.replay (testDisk 30) 7 2 5 p7_2_12293 b7_2_12293 = true := by decide +kernel


def p7_2_6147 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 435389836) (.leaf 488744063)) (.leaf 532029218)) (.split (.leaf 596835984) (.leaf 642958465)))) (.leaf (.split (.split (.leaf 477865516) (.leaf 565413498)) (.leaf 624171658)))) (.leaf (.split (.split (.split (.leaf 449778020) (.leaf 506006044)) (.leaf 550468784)) (.split (.leaf 614020430) (.leaf 659478944)))))

theorem h7_2_6147 : Box.replay (testDisk 30) 7 2 5 p7_2_6147 b7_2_6147 = true := by decide +kernel


def p7_2_1537 : Plan := (.split (.leaf (.split (.split (.leaf 433471943) (.leaf 534207081)) (.leaf 599015624))) (.leaf (.split (.split (.split (.split (.leaf 433854192) (.leaf 465579882)) (.leaf 493474723)) (.leaf 539517542)) (.split (.leaf 605999506) (.leaf 652730874)))))

theorem h7_2_1537 : Box.replay (testDisk 30) 7 2 5 p7_2_1537 b7_2_1537 = true := by decide +kernel


def p7_2_1538 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 401161852) (.leaf 501729089)) (.leaf 569143808))) (.leaf (.split (.split (.leaf 446620154) (.leaf 536291946)) (.leaf 598283914)))) (.leaf (.split (.split (.leaf 433794822) (.leaf 532578624)) (.leaf 597675098)))) (.leaf (.split (.split (.leaf 438996882) (.leaf 530942092)) (.leaf 593661456)))) (.leaf (.split (.split (.split (.leaf 460767406) (.leaf 511041650)) (.leaf 552373461)) (.split (.leaf 613275440) (.leaf 656349158)))))

theorem h7_2_1538 : Box.replay (testDisk 30) 7 2 5 p7_2_1538 b7_2_1538 = true := by decide +kernel


end Borcea.DataRank.Replay
