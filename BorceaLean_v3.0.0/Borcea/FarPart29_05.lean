import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_7_233 : Plan := (.split (.leaf (.split (.leaf 156633910) (.leaf 507560632))) (.split (.leaf (.split (.leaf 156633910) (.leaf 511578966))) (.split (.leaf (.split (.leaf 126805600) (.leaf 509814176))) (.leaf (.split (.leaf 129389324) (.leaf 508449973))))))

theorem h29_7_233 : Box.replay (testDisk 30) 29 7 22 p29_7_233 b29_7_233 = true := by decide +kernel


def p29_7_117 : Plan := (.split (.leaf (.leaf 512273951)) (.split (.leaf (.leaf 175474974)) (.leaf (.leaf 346758154))))

theorem h29_7_117 : Box.replay (testDisk 30) 29 7 22 p29_7_117 b29_7_117 = true := by decide +kernel


def p29_7_118 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 126669592) (.leaf 334422020)) (.leaf 484427336)) (.leaf 515222660))) (.leaf (.split (.split (.leaf 130811392) (.leaf 476791866)) (.leaf 513905604)))) (.leaf (.leaf 514385256))) (.split (.leaf (.leaf 508055777)) (.leaf (.split (.split (.leaf 135620671) (.leaf 485537480)) (.leaf 517025563)))))

theorem h29_7_118 : Box.replay (testDisk 30) 29 7 22 p29_7_118 b29_7_118 = true := by decide +kernel

def p29_7_119 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 126024444) (.leaf 323811658)) (.leaf 469373169)) (.leaf 511905319))) (.leaf (.split (.split (.leaf 129389324) (.leaf 462849291)) (.leaf 510529586)))) (.split (.leaf (.split (.split (.leaf 123680976) (.leaf 478682286)) (.leaf 514269754))) (.leaf (.split (.split (.split (.leaf 121956197) (.leaf 323882808)) (.leaf 472724408)) (.leaf 512882392))))) (.leaf (.leaf 319029136)))

theorem h29_7_119 : Box.replay (testDisk 30) 29 7 22 p29_7_119 b29_7_119 = true := by decide +kernel



end Borcea.DataRank.Replay
