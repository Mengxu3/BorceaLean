import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_5_19 : Plan := (.split (.leaf (.leaf 462337870)) (.leaf (.split (.split (.leaf 331722200) (.leaf 471065198)) (.leaf 508970818))))

theorem h22_5_19 : Box.replay (testDisk 30) 22 5 17 p22_5_19 b22_5_19 = true := by decide +kernel


def p22_5_5 : Plan := (.split (.split (.split (.leaf (.leaf 154956092)) (.leaf (.leaf 317622187))) (.leaf (.leaf 133803432))) (.leaf (.split (.leaf 263364564) (.leaf 494518706))))

theorem h22_5_5 : Box.replay (testDisk 30) 22 5 17 p22_5_5 b22_5_5 = true := by decide +kernel


def p22_5_192 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 329181822) (.leaf 465129600)) (.leaf 502909175)) (.leaf 542253814))) (.leaf (.split (.split (.split (.split (.leaf 309155160) (.leaf 391412423)) (.leaf 459825662)) (.leaf 503499902)) (.leaf 545272441)))) (.leaf (.split (.leaf 414712611) (.leaf 558129556)))) (.split (.split (.leaf (.split (.leaf 289771524) (.leaf 537309173))) (.leaf (.split (.leaf 296108763) (.leaf 543823484)))) (.leaf (.split (.leaf 324710950) (.leaf 543307651)))))

theorem h22_5_192 : Box.replay (testDisk 30) 22 5 17 p22_5_192 b22_5_192 = true := by decide +kernel

def p22_5_193 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 337202086) (.leaf 511077768)) (.leaf 555438199))) (.leaf (.split (.split (.leaf 304021068) (.leaf 506906436)) (.leaf 551197894)))) (.leaf (.split (.split (.split (.split (.leaf 283289099) (.leaf 381133904)) (.leaf 458883358)) (.leaf 506990156)) (.leaf 553843087)))) (.leaf (.split (.split (.leaf 346781010) (.leaf 513851798)) (.leaf 558129556)))) (.split (.leaf (.split (.split (.split (.leaf 260571386) (.leaf 442551560)) (.leaf 504438574)) (.leaf 550959450))) (.leaf (.split (.leaf 296424054) (.leaf 550049537)))))

theorem h22_5_193 : Box.replay (testDisk 30) 22 5 17 p22_5_193 b22_5_193 = true := by decide +kernel



end Borcea.DataRank.Replay
