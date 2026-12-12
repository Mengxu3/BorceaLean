import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_26 : Plan := (.split (.split (.leaf (.leaf 166720944)) (.split (.split (.leaf (.leaf 118722873)) (.leaf (.leaf 141381754))) (.leaf (.split (.split (.split (.split (.leaf 70250752) (.leaf 91832631)) (.leaf 115310016)) (.leaf 154172062)) (.leaf 228755818))))) (.split (.split (.split (.leaf (.leaf 178068455)) (.leaf (.leaf 410801880))) (.split (.leaf (.leaf 166586624)) (.leaf (.leaf 340263748)))) (.leaf (.leaf 317930862))))

theorem h6_2_26 : Box.replay (testDisk 30) 6 2 4 p6_2_26 b6_2_26 = true := by decide +kernel

def p6_2_27 : Plan := (.split (.leaf (.split (.split (.leaf 73163516) (.leaf 152723845)) (.leaf 226379744))) (.split (.split (.split (.leaf (.leaf 152634398)) (.leaf (.split (.leaf 219423832) (.leaf 452255316)))) (.split (.leaf (.leaf 141483953)) (.leaf (.split (.leaf 175862456) (.leaf 422702362))))) (.split (.leaf (.split (.split (.leaf 196382402) (.leaf 340686688)) (.leaf 434672586))) (.split (.leaf (.leaf 143579084)) (.leaf (.leaf 496198629))))))

theorem h6_2_27 : Box.replay (testDisk 30) 6 2 4 p6_2_27 b6_2_27 = true := by decide +kernel


def p6_2_448 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 284455401) (.leaf 434493390)) (.leaf 522241464))) (.leaf (.split (.split (.split (.leaf 298270670) (.leaf 389317312)) (.leaf 453084760)) (.leaf 541728583)))) (.split (.leaf (.split (.leaf 281882778) (.leaf 521251401))) (.leaf (.split (.split (.leaf 290732092) (.leaf 448418083)) (.leaf 538321430))))) (.split (.split (.leaf (.split (.leaf 291995017) (.leaf 522320775))) (.leaf (.leaf 438293931))) (.split (.leaf (.split (.leaf 284455401) (.leaf 517206646))) (.leaf (.leaf 405193404)))))

theorem h6_2_448 : Box.replay (testDisk 30) 6 2 4 p6_2_448 b6_2_448 = true := by decide +kernel

def p6_2_449 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 393452288) (.leaf 469546376)) (.leaf 525150463)) (.leaf 602468223))) (.leaf (.split (.split (.split (.split (.leaf 347134400) (.leaf 395580562)) (.leaf 436781514)) (.leaf 498713530)) (.leaf 583408700)))) (.leaf (.split (.leaf 482859134) (.leaf 639268532))))

theorem h6_2_449 : Box.replay (testDisk 30) 6 2 4 p6_2_449 b6_2_449 = true := by decide +kernel


def p6_2_450 : Plan := (.split (.split (.split (.leaf (.split (.leaf 284508667) (.leaf 519807567))) (.leaf (.split (.split (.leaf 282633032) (.leaf 441667048)) (.leaf 532937252)))) (.leaf (.split (.split (.split (.leaf 262289415) (.leaf 355721296)) (.leaf 428480050)) (.leaf 523414645)))) (.split (.split (.leaf (.split (.leaf 276726100) (.leaf 511796880))) (.leaf (.leaf 361657550))) (.split (.leaf (.split (.leaf 268770000) (.leaf 507262695))) (.leaf (.split (.leaf 300584240) (.leaf 536338016))))))

theorem h6_2_450 : Box.replay (testDisk 30) 6 2 4 p6_2_450 b6_2_450 = true := by decide +kernel

def p6_2_451 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 312014664) (.leaf 470595784)) (.leaf 558503413))) (.leaf (.leaf 459710528))) (.split (.leaf (.split (.split (.leaf 285945752) (.leaf 453780045)) (.leaf 547010576))) (.leaf (.leaf 430018346)))) (.leaf (.split (.leaf 437394520) (.leaf 615524804))))

theorem h6_2_451 : Box.replay (testDisk 30) 6 2 4 p6_2_451 b6_2_451 = true := by decide +kernel


def p6_2_113 : Plan := (.split (.split (.leaf (.split (.leaf 381120127) (.leaf 567764672))) (.leaf (.leaf 526635392))) (.split (.leaf (.split (.split (.leaf 279299271) (.leaf 433525797)) (.leaf 522536200))) (.leaf (.leaf 504527568))))

theorem h6_2_113 : Box.replay (testDisk 30) 6 2 4 p6_2_113 b6_2_113 = true := by decide +kernel


def p6_2_57 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 483222358) (.leaf 519614240)) (.leaf 550386764)) (.leaf 598827020)) (.split (.leaf 666494320) (.split (.leaf 721079695) (.leaf 746223799))))) (.split (.split (.leaf (.split (.leaf 483452524) (.leaf 657393454))) (.leaf (.split (.leaf 566205483) (.leaf 722588686)))) (.leaf (.leaf 567790888))))

theorem h6_2_57 : Box.replay (testDisk 30) 6 2 4 p6_2_57 b6_2_57 = true := by decide +kernel



end Borcea.DataRank.Replay
