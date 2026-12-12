import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_6_12 : Plan := (.split (.split (.split (.split (.leaf (.split (.split (.leaf 314373983) (.leaf 502667084)) (.leaf 537088710))) (.leaf (.split (.split (.leaf 288941797) (.leaf 505572360)) (.leaf 544299756)))) (.leaf (.split (.leaf 416148656) (.leaf 552555554)))) (.split (.leaf (.leaf 262173698)) (.leaf (.leaf 279093649)))) (.split (.split (.leaf (.split (.leaf 319462880) (.leaf 557641728))) (.leaf (.leaf 349817842))) (.leaf (.split (.split (.leaf 299102144) (.leaf 512452851)) (.leaf 555440272)))))

theorem h29_6_12 : Box.replay (testDisk 30) 29 6 23 p29_6_12 b29_6_12 = true := by decide +kernel

def p29_6_13 : Plan := (.split (.split (.leaf (.leaf 398923270)) (.leaf (.split (.split (.leaf 268753571) (.leaf 504578313)) (.leaf 544067389)))) (.split (.leaf (.split (.leaf 195454112) (.leaf 520818396))) (.leaf (.leaf 241169257))))

theorem h29_6_13 : Box.replay (testDisk 30) 29 6 23 p29_6_13 b29_6_13 = true := by decide +kernel


def p29_6_7 : Plan := (.split (.split (.leaf (.leaf 500687604)) (.leaf (.leaf 335240484))) (.split (.leaf (.split (.leaf 274456204) (.leaf 559620663))) (.leaf (.leaf 310010078))))

theorem h29_6_7 : Box.replay (testDisk 30) 29 6 23 p29_6_7 b29_6_7 = true := by decide +kernel



end Borcea.DataRank.Replay
