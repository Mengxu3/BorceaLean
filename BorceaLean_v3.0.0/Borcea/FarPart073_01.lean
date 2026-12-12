import Borcea.FarBoxes073
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_3_419 : Plan := (.split (.split (.leaf (.split (.split (.leaf 38891608) (.leaf 105363496)) (.leaf 164226692))) (.leaf (.leaf 152465443))) (.split (.split (.leaf (.leaf 47094590)) (.split (.leaf (.leaf 40664864)) (.leaf (.split (.split (.leaf 35942098) (.leaf 102704942)) (.leaf 161060608))))) (.leaf (.leaf 66384564))))

theorem h7_3_419 : Box.replay (testDisk 30) 7 3 4 p7_3_419 b7_3_419 = true := by decide +kernel


def p7_3_210 : Plan := (.leaf (.leaf 60727200))

theorem h7_3_210 : Box.replay (testDisk 30) 7 3 4 p7_3_210 b7_3_210 = true := by decide +kernel

def p7_3_844 : Plan := (.split (.leaf (.leaf 68896981)) (.split (.split (.split (.leaf (.leaf 73399430)) (.leaf (.split (.split (.leaf 56173771) (.leaf 141163016)) (.leaf 214978128)))) (.leaf (.split (.split (.leaf 58857424) (.leaf 143634494)) (.leaf 214226979)))) (.split (.split (.leaf (.leaf 56173771)) (.leaf (.split (.leaf 58053708) (.leaf 213431622)))) (.split (.leaf (.leaf 55175458)) (.leaf (.split (.split (.leaf 53400888) (.leaf 138621467)) (.leaf 209597007)))))))

theorem h7_3_844 : Box.replay (testDisk 30) 7 3 4 p7_3_844 b7_3_844 = true := by decide +kernel

def p7_3_845 : Plan := (.split (.leaf (.leaf 74182915)) (.split (.leaf (.split (.leaf 61503784) (.leaf 215759483))) (.split (.split (.leaf (.leaf 57837313)) (.leaf (.split (.split (.leaf 52377718) (.leaf 136911984)) (.leaf 208049697)))) (.split (.leaf (.leaf 60499168)) (.split (.leaf (.split (.leaf 55947646) (.leaf 211120781))) (.leaf (.split (.split (.split (.split (.leaf 47662004) (.leaf 72298704)) (.leaf 92821552)) (.leaf 132604728)) (.leaf 203367134))))))))

theorem h7_3_845 : Box.replay (testDisk 30) 7 3 4 p7_3_845 b7_3_845 = true := by decide +kernel


def p7_3_846 : Plan := (.split (.split (.leaf (.leaf 52503410)) (.leaf (.split (.split (.leaf 34916084) (.leaf 98266454)) (.leaf 156935679)))) (.split (.split (.split (.leaf (.leaf 53484868)) (.leaf (.leaf 178234286))) (.split (.leaf (.leaf 52503410)) (.leaf (.leaf 138580162)))) (.leaf (.leaf 120791888))))

theorem h7_3_846 : Box.replay (testDisk 30) 7 3 4 p7_3_846 b7_3_846 = true := by decide +kernel

def p7_3_847 : Plan := (.split (.leaf (.split (.split (.leaf 36613296) (.leaf 102558216)) (.leaf 160991504))) (.split (.split (.split (.leaf (.leaf 47786758)) (.leaf (.leaf 93078576))) (.split (.leaf (.leaf 46773166)) (.leaf (.split (.split (.leaf 48684469) (.leaf 130949344)) (.leaf 201816210))))) (.split (.leaf (.leaf 77076090)) (.split (.leaf (.leaf 44983124)) (.leaf (.leaf 171401425))))))

theorem h7_3_847 : Box.replay (testDisk 30) 7 3 4 p7_3_847 b7_3_847 = true := by decide +kernel


def p7_3_106 : Plan := (.split (.split (.split (.split (.leaf (.leaf 45343428)) (.leaf (.leaf 30501865))) (.leaf (.split (.split (.split (.leaf 20967405) (.leaf 42478208)) (.leaf 68089992)) (.leaf 108814744)))) (.split (.split (.leaf (.leaf 25821540)) (.leaf (.leaf 144207068))) (.split (.leaf (.leaf 20048460)) (.leaf (.leaf 53648728))))) (.split (.split (.leaf (.leaf 125048458)) (.split (.leaf (.leaf 58212554)) (.leaf (.leaf 270831044)))) (.leaf (.leaf 242074667))))

theorem h7_3_106 : Box.replay (testDisk 30) 7 3 4 p7_3_106 b7_3_106 = true := by decide +kernel

def p7_3_214 : Plan := (.split (.leaf (.leaf 26481075)) (.split (.split (.leaf (.leaf 17988906)) (.leaf (.leaf 18084712))) (.split (.leaf (.leaf 23482488)) (.split (.split (.leaf (.leaf 21651294)) (.leaf (.leaf 16806860))) (.split (.leaf (.leaf 64464452)) (.leaf (.split (.leaf 14963034) (.leaf 102558216))))))))

theorem h7_3_214 : Box.replay (testDisk 30) 7 3 4 p7_3_214 b7_3_214 = true := by decide +kernel


end Borcea.DataRank.Replay
