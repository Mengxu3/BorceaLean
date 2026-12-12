import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_275 : Plan := (.leaf (.split (.split (.split (.split (.leaf 373071535) (.leaf 406369509)) (.leaf 435307590)) (.leaf 484748128)) (.leaf 557184654)))

theorem h7_2_275 : Box.replay (testDisk 30) 7 2 5 p7_2_275 b7_2_275 = true := by decide +kernel


def p7_2_69 : Plan := (.split (.split (.split (.split (.leaf (.leaf 247922592)) (.leaf (.split (.leaf 292410328) (.leaf 447068402)))) (.split (.leaf (.leaf 272550989)) (.leaf (.leaf 317857940)))) (.leaf (.leaf 320776792))) (.split (.split (.split (.leaf (.split (.split (.leaf 331740829) (.leaf 428413197)) (.leaf 499237789))) (.leaf (.split (.leaf 427222591) (.leaf 575164721)))) (.leaf (.split (.leaf 434063658) (.leaf 574193448)))) (.split (.leaf (.split (.split (.split (.split (.leaf 350645436) (.leaf 385332272)) (.leaf 415497783)) (.leaf 465493892)) (.leaf 539558784))) (.leaf (.split (.leaf 401381130) (.leaf 561249742))))))

theorem h7_2_69 : Box.replay (testDisk 30) 7 2 5 p7_2_69 b7_2_69 = true := by decide +kernel


def p7_2_35 : Plan := (.split (.split (.leaf (.leaf 423261437)) (.leaf (.split (.leaf 379017686) (.leaf 558535344)))) (.split (.leaf (.leaf 326243712)) (.leaf (.split (.split (.split (.leaf 320518832) (.leaf 389467748)) (.leaf 442780200)) (.leaf 520974226)))))

theorem h7_2_35 : Box.replay (testDisk 30) 7 2 5 p7_2_35 b7_2_35 = true := by decide +kernel


def p7_2_9 : Plan := (.split (.split (.split (.split (.leaf (.leaf 152990414)) (.leaf (.split (.leaf 143808528) (.leaf 276474312)))) (.split (.leaf (.leaf 105964379)) (.leaf (.leaf 217372822)))) (.leaf (.leaf 131386094))) (.split (.split (.split (.split (.leaf (.leaf 292077846)) (.leaf (.leaf 492012832))) (.split (.leaf (.leaf 315978611)) (.leaf (.leaf 504690755)))) (.leaf (.leaf 467535656))) (.split (.split (.leaf (.leaf 277818328)) (.leaf (.leaf 450048564))) (.leaf (.leaf 461636226)))))

theorem h7_2_9 : Box.replay (testDisk 30) 7 2 5 p7_2_9 b7_2_9 = true := by decide +kernel


def p7_2_5 : Plan := (.split (.split (.leaf (.leaf 373165463)) (.split (.split (.leaf (.split (.leaf 388085966) (.leaf 558598608))) (.leaf (.split (.split (.split (.leaf 284054461) (.leaf 355837052)) (.leaf 415495144)) (.leaf 499061278)))) (.leaf (.split (.leaf 270122220) (.leaf 491586200))))) (.split (.leaf (.leaf 148564724)) (.split (.split (.split (.leaf (.leaf 257512164)) (.leaf (.leaf 307723996))) (.leaf (.leaf 344665005))) (.split (.split (.leaf (.leaf 235260093)) (.leaf (.leaf 283933301))) (.leaf (.split (.split (.split (.leaf 191260194) (.leaf 261591888)) (.leaf 322846997)) (.leaf 422483690)))))))

theorem h7_2_5 : Box.replay (testDisk 30) 7 2 5 p7_2_5 b7_2_5 = true := by decide +kernel


def p7_2_24576 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.leaf 404259701) (.leaf 457275814)) (.leaf 501409980)) (.leaf 568240570))) (.leaf (.split (.split (.split (.leaf 405384436) (.leaf 459736070)) (.leaf 503892720)) (.leaf 571824912)))) (.leaf (.split (.leaf 456232157) (.leaf 608408216)))) (.leaf (.split (.split (.split (.split (.leaf 401007156) (.leaf 430196732)) (.leaf 455787088)) (.leaf 500266210)) (.split (.leaf 569221212) (.leaf 618114784)))))

theorem h7_2_24576 : Box.replay (testDisk 30) 7 2 5 p7_2_24576 b7_2_24576 = true := by decide +kernel

def p7_2_49154 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 407057384) (.leaf 435491378)) (.leaf 461523760)) (.leaf 506728847)) (.split (.leaf 575022360) (.leaf 623391813)))) (.leaf (.split (.split (.split (.split (.leaf 407361329) (.leaf 437729729)) (.leaf 464378221)) (.leaf 509511604)) (.split (.leaf 577630776) (.leaf 626579200))))) (.leaf (.split (.split (.leaf 451170826) (.leaf 547719334)) (.leaf 609714062))))

theorem h7_2_49154 : Box.replay (testDisk 30) 7 2 5 p7_2_49154 b7_2_49154 = true := by decide +kernel


end Borcea.DataRank.Replay
