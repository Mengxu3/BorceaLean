import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_16 : Plan := (.leaf (.leaf 205654278))

theorem h7_2_16 : Box.replay (testDisk 30) 7 2 5 p7_2_16 b7_2_16 = true := by decide +kernel

def p7_2_136 : Plan := (.split (.split (.leaf (.split (.split (.leaf 322258019) (.leaf 405919164)) (.leaf 469159866))) (.split (.leaf (.leaf 296711114)) (.leaf (.split (.split (.split (.leaf 274612967) (.leaf 322258019)) (.leaf 364083164)) (.leaf 433879896))))) (.leaf (.leaf 417343528)))

theorem h7_2_136 : Box.replay (testDisk 30) 7 2 5 p7_2_136 b7_2_136 = true := by decide +kernel

def p7_2_2192 : Plan := (.split (.split (.leaf (.split (.split (.leaf 337672899) (.leaf 425242114)) (.leaf 491784160))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 348839121) (.leaf 374082936)) (.leaf 397718864)) (.leaf 439727666)) (.leaf 508163897))) (.leaf (.split (.split (.split (.leaf 357325056) (.leaf 405221165)) (.leaf 447126974)) (.leaf 513578598)))) (.leaf (.leaf 463414426)))) (.split (.leaf (.split (.split (.leaf 329241207) (.leaf 417818036)) (.leaf 484265945))) (.leaf (.split (.split (.split (.leaf 350033425) (.leaf 399857724)) (.leaf 442341450)) (.leaf 509715826)))))

theorem h7_2_2192 : Box.replay (testDisk 30) 7 2 5 p7_2_2192 b7_2_2192 = true := by decide +kernel

def p7_2_2193 : Plan := (.leaf (.leaf 442144312))

theorem h7_2_2193 : Box.replay (testDisk 30) 7 2 5 p7_2_2193 b7_2_2193 = true := by decide +kernel


def p7_2_8776 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 374090109) (.leaf 465184040)) (.leaf 530968812))) (.leaf (.split (.split (.split (.leaf 381211918) (.leaf 432234472)) (.leaf 474072880)) (.leaf 540923286)))) (.leaf (.split (.split (.split (.split (.leaf 372890029) (.leaf 400274204)) (.leaf 424562113)) (.leaf 467877888)) (.leaf 535402304)))) (.leaf (.leaf 453773912)))

theorem h7_2_8776 : Box.replay (testDisk 30) 7 2 5 p7_2_8776 b7_2_8776 = true := by decide +kernel

def p7_2_8777 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 388027982) (.leaf 439060320)) (.leaf 482733441)) (.leaf 549821409))) (.leaf (.split (.split (.split (.split (.leaf 392399432) (.leaf 420276976)) (.leaf 445797160)) (.leaf 489977920)) (.split (.leaf 558350364) (.leaf 607781724))))) (.split (.leaf (.split (.split (.split (.leaf 388734854) (.leaf 441411760)) (.leaf 483719702)) (.leaf 551400078))) (.leaf (.split (.split (.split (.leaf 392424748) (.leaf 445928833)) (.leaf 490939512)) (.leaf 558497412))))) (.leaf (.split (.leaf 445393235) (.leaf 598830113))))

theorem h7_2_8777 : Box.replay (testDisk 30) 7 2 5 p7_2_8777 b7_2_8777 = true := by decide +kernel


def p7_2_4389 : Plan := (.split (.leaf (.split (.split (.split (.split (.leaf 363249920) (.leaf 390216271)) (.leaf 416214016)) (.leaf 460458683)) (.leaf 529455786))) (.split (.split (.leaf (.split (.split (.split (.split (.leaf 383468132) (.leaf 412776215)) (.leaf 437849495)) (.leaf 483516596)) (.leaf 552926114))) (.leaf (.split (.split (.split (.leaf 383123364) (.leaf 438932434)) (.leaf 483305610)) (.leaf 553236636)))) (.leaf (.split (.leaf 424664012) (.leaf 585836627)))))

theorem h7_2_4389 : Box.replay (testDisk 30) 7 2 5 p7_2_4389 b7_2_4389 = true := by decide +kernel


def p7_2_2195 : Plan := (.leaf (.split (.split (.leaf 422720929) (.leaf 520077351)) (.leaf 585615551)))

theorem h7_2_2195 : Box.replay (testDisk 30) 7 2 5 p7_2_2195 b7_2_2195 = true := by decide +kernel


def p7_2_1098 : Plan := (.split (.split (.split (.leaf (.split (.leaf 343729508) (.leaf 493994412))) (.leaf (.split (.split (.leaf 354966965) (.leaf 447329229)) (.leaf 514759272)))) (.leaf (.split (.split (.split (.leaf 337678548) (.leaf 389368717)) (.leaf 433309376)) (.leaf 501781072)))) (.leaf (.leaf 400718998)))

theorem h7_2_1098 : Box.replay (testDisk 30) 7 2 5 p7_2_1098 b7_2_1098 = true := by decide +kernel

def p7_2_1099 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 364337829) (.leaf 462604184)) (.leaf 531611168))) (.leaf (.split (.split (.leaf 385902492) (.leaf 484434014)) (.leaf 553879548)))) (.leaf (.split (.split (.split (.split (.leaf 369596896) (.leaf 399821452)) (.leaf 427205264)) (.leaf 472731418)) (.leaf 544222546)))) (.leaf (.split (.split (.leaf 398450284) (.leaf 501466496)) (.leaf 568758715))))

theorem h7_2_1099 : Box.replay (testDisk 30) 7 2 5 p7_2_1099 b7_2_1099 = true := by decide +kernel



end Borcea.DataRank.Replay
