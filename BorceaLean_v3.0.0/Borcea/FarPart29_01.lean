import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_6_4 : Plan := (.split (.leaf (.leaf 335215690)) (.split (.split (.split (.leaf (.leaf 473746488)) (.split (.split (.split (.leaf (.leaf 432864224)) (.leaf (.leaf 417001676))) (.leaf (.split (.split (.leaf 297468880) (.leaf 495987708)) (.leaf 526671244)))) (.leaf (.leaf 456597029)))) (.split (.leaf (.leaf 402106632)) (.split (.leaf (.split (.leaf 214724268) (.leaf 518478348))) (.leaf (.leaf 259149638))))) (.split (.leaf (.leaf 490576596)) (.split (.leaf (.leaf 491788309)) (.leaf (.split (.leaf 210234412) (.leaf 507067678)))))))

theorem h29_6_4 : Box.replay (testDisk 30) 29 6 23 p29_6_4 b29_6_4 = true := by decide +kernel

def p29_6_5 : Plan := (.split (.split (.split (.leaf (.leaf 148380199)) (.leaf (.leaf 336344752))) (.leaf (.leaf 130574400))) (.split (.leaf (.leaf 455109090)) (.split (.leaf (.leaf 379889888)) (.leaf (.leaf 289344018)))))

theorem h29_6_5 : Box.replay (testDisk 30) 29 6 23 p29_6_5 b29_6_5 = true := by decide +kernel



end Borcea.DataRank.Replay
