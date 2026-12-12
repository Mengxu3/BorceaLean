import Borcea.FarBoxes23
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p23_6_2 : Plan := (.split (.split (.leaf (.leaf 214309050)) (.split (.split (.split (.leaf (.leaf 343098120)) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 397812440) (.leaf 428536608)) (.leaf 457128301)) (.leaf 484513984)) (.leaf 500170535))) (.leaf (.leaf 386519515))) (.leaf (.leaf 413779267)))) (.split (.leaf (.leaf 283541357)) (.leaf (.leaf 368089708)))) (.leaf (.split (.split (.leaf 296027308) (.leaf 411030923)) (.leaf 484150026))))) (.split (.split (.leaf (.leaf 146531252)) (.leaf (.leaf 104057392))) (.leaf (.leaf 206740364))))

theorem h23_6_2 : Box.replay (testDisk 30) 23 6 17 p23_6_2 b23_6_2 = true := by decide +kernel

def p23_6_6 : Plan := (.split (.split (.split (.split (.leaf (.leaf 436710001)) (.leaf (.leaf 474049900))) (.leaf (.split (.leaf 409215184) (.leaf 507412548)))) (.split (.leaf (.leaf 480859491)) (.leaf (.split (.leaf 392919614) (.leaf 516982778))))) (.split (.split (.leaf (.leaf 411030923)) (.split (.leaf (.split (.leaf 368658912) (.leaf 510822612))) (.leaf (.leaf 371175296)))) (.leaf (.split (.split (.split (.leaf 301574094) (.leaf 390425134)) (.leaf 465128428)) (.leaf 498199734)))))

theorem h23_6_6 : Box.replay (testDisk 30) 23 6 17 p23_6_6 b23_6_6 = true := by decide +kernel


end Borcea.DataRank.Replay
