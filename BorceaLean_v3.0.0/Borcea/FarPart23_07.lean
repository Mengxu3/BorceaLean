import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_6_14 : Plan := (.split (.leaf (.leaf 450095184)) (.split (.leaf (.leaf 308167236)) (.leaf (.leaf 449951904))))

theorem h23_6_14 : Box.replay (testDisk 30) 23 6 17 p23_6_14 b23_6_14 = true := by decide +kernel

def p23_6_30 : Plan := (.split (.split (.split (.leaf (.leaf 319629220)) (.split (.split (.split (.leaf (.leaf 292477135)) (.leaf (.leaf 490975213))) (.leaf (.split (.split (.split (.leaf 203000042) (.leaf 365361892)) (.leaf 481969507)) (.leaf 513481208)))) (.leaf (.leaf 496907980)))) (.split (.leaf (.leaf 336220034)) (.leaf (.split (.split (.split (.split (.leaf 193862382) (.leaf 279676906)) (.leaf 353592902)) (.leaf 471677837)) (.leaf 510072826))))) (.split (.leaf (.leaf 514732619)) (.leaf (.split (.split (.leaf 194509746) (.leaf 459433020)) (.leaf 507302680)))))

theorem h23_6_30 : Box.replay (testDisk 30) 23 6 17 p23_6_30 b23_6_30 = true := by decide +kernel

def p23_6_31 : Plan := (.split (.leaf (.leaf 473810848)) (.split (.split (.split (.split (.leaf (.leaf 267091464)) (.leaf (.leaf 492127508))) (.split (.leaf (.split (.split (.split (.leaf 171693312) (.leaf 347018683)) (.leaf 475408704)) (.leaf 513059216))) (.leaf (.leaf 285352688)))) (.leaf (.leaf 497025386))) (.leaf (.leaf 493696434))))

theorem h23_6_31 : Box.replay (testDisk 30) 23 6 17 p23_6_31 b23_6_31 = true := by decide +kernel



end Borcea.DataRank.Replay
