import Borcea.FarBoxes22
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p22_6_2 : Plan := (.split (.split (.split (.leaf (.leaf 192100372)) (.split (.leaf (.leaf 149389520)) (.leaf (.leaf 146257160)))) (.split (.split (.leaf (.split (.leaf 212916046) (.leaf 401875164))) (.leaf (.leaf 306866100))) (.split (.leaf (.leaf 260644117)) (.leaf (.leaf 302136128))))) (.split (.split (.leaf (.leaf 268221494)) (.split (.split (.leaf (.leaf 346984066)) (.leaf (.leaf 211432426))) (.leaf (.leaf 232968871)))) (.split (.split (.leaf (.leaf 112291548)) (.leaf (.leaf 71865768))) (.leaf (.leaf 141692704)))))

theorem h22_6_2 : Box.replay (testDisk 30) 22 6 16 p22_6_2 b22_6_2 = true := by decide +kernel

def p22_6_3 : Plan := (.split (.split (.leaf (.leaf 367725452)) (.split (.leaf (.leaf 339356570)) (.leaf (.leaf 376955234)))) (.split (.split (.split (.split (.leaf (.leaf 321669768)) (.leaf (.leaf 345075511))) (.leaf (.split (.leaf 315412378) (.leaf 492099263)))) (.leaf (.split (.split (.leaf 222219194) (.leaf 388758403)) (.leaf 483656676)))) (.split (.leaf (.leaf 349446528)) (.split (.leaf (.leaf 334610632)) (.split (.leaf (.leaf 522495716)) (.split (.leaf (.leaf 301027248)) (.leaf (.leaf 522734282))))))))

theorem h22_6_3 : Box.replay (testDisk 30) 22 6 16 p22_6_3 b22_6_3 = true := by decide +kernel



end Borcea.DataRank.Replay
