import Borcea.FarBoxes29
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p29_7_2 : Plan := (.split (.split (.split (.leaf (.leaf 293957370)) (.split (.leaf (.leaf 223266258)) (.leaf (.leaf 196882841)))) (.split (.split (.leaf (.split (.split (.leaf 324125330) (.leaf 443020519)) (.leaf 489782696))) (.leaf (.split (.leaf 433461968) (.leaf 508839728)))) (.split (.leaf (.leaf 351365861)) (.leaf (.leaf 405256162))))) (.split (.split (.leaf (.leaf 346943541)) (.split (.leaf (.leaf 137702288)) (.leaf (.leaf 62085868)))) (.split (.leaf (.leaf 369182290)) (.leaf (.split (.split (.leaf 163733842) (.leaf 317085857)) (.leaf 435284170))))))

theorem h29_7_2 : Box.replay (testDisk 30) 29 7 22 p29_7_2 b29_7_2 = true := by decide +kernel

def p29_7_12 : Plan := (.split (.split (.leaf (.leaf 401075916)) (.leaf (.leaf 394136884))) (.split (.leaf (.split (.leaf 257622273) (.leaf 513293401))) (.leaf (.leaf 259001603))))

theorem h29_7_12 : Box.replay (testDisk 30) 29 7 22 p29_7_12 b29_7_12 = true := by decide +kernel

def p29_7_13 : Plan := (.split (.leaf (.split (.leaf 287977708) (.leaf 496463596))) (.split (.split (.leaf (.leaf 279055598)) (.split (.split (.leaf (.leaf 264841942)) (.leaf (.split (.split (.leaf 160003136) (.leaf 484187994)) (.leaf 513198676)))) (.split (.leaf (.split (.split (.leaf 166807633) (.leaf 473022312)) (.leaf 509348020))) (.leaf (.leaf 196725280))))) (.split (.split (.leaf (.leaf 342874633)) (.split (.leaf (.split (.split (.leaf 172976688) (.leaf 461043200)) (.leaf 506746477))) (.leaf (.leaf 204305704)))) (.leaf (.split (.split (.split (.leaf 135364866) (.leaf 295066456)) (.leaf 418517980)) (.leaf 499914048))))))

theorem h29_7_13 : Box.replay (testDisk 30) 29 7 22 p29_7_13 b29_7_13 = true := by decide +kernel



end Borcea.DataRank.Replay
