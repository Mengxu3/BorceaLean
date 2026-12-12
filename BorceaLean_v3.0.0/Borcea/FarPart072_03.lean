import Borcea.FarBoxes072
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_2_1539 : Plan := (.split (.leaf (.split (.split (.leaf 427747858) (.leaf 527954496)) (.leaf 593459657))) (.leaf (.split (.split (.leaf 465889138) (.leaf 559365332)) (.leaf 619901678))))

theorem h7_2_1539 : Box.replay (testDisk 30) 7 2 5 p7_2_1539 b7_2_1539 = true := by decide +kernel


def p7_2_6160 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 468699070) (.leaf 520359232)) (.leaf 561579312)) (.split (.leaf 622924532) (.split (.leaf 666571208) (.leaf 685533216))))) (.leaf (.split (.split (.leaf 505306057) (.leaf 590086462)) (.split (.leaf 646160096) (.split (.leaf 687920653) (.leaf 707472220)))))) (.leaf (.split (.split (.split (.leaf 485565888) (.leaf 538990080)) (.split (.leaf 579337842) (.leaf 612304200))) (.split (.split (.leaf 639013490) (.leaf 662302453)) (.split (.leaf 683442413) (.split (.leaf 704323584) (.leaf 713989878)))))))

theorem h7_2_6160 : Box.replay (testDisk 30) 7 2 5 p7_2_6160 b7_2_6160 = true := by decide +kernel

def p7_2_6161 : Plan := (.leaf (.split (.split (.split (.leaf 498828960) (.leaf 547284000)) (.leaf 585503224)) (.split (.leaf 642191831) (.split (.leaf 683894287) (.split (.leaf 703824180) (.leaf 712838379))))))

theorem h7_2_6161 : Box.replay (testDisk 30) 7 2 5 p7_2_6161 b7_2_6161 = true := by decide +kernel


def p7_2_3081 : Plan := (.split (.split (.split (.leaf (.split (.split (.leaf 534189748) (.leaf 613639062)) (.split (.leaf 665589688) (.leaf 708177790)))) (.leaf (.split (.split (.leaf 558580288) (.leaf 632848522)) (.split (.leaf 682903408) (.leaf 727759523))))) (.leaf (.split (.split (.leaf 549813189) (.leaf 626934626)) (.split (.leaf 679145428) (.split (.leaf 723876043) (.leaf 743542102)))))) (.leaf (.split (.split (.leaf 553864536) (.leaf 629565608)) (.split (.leaf 679583421) (.split (.leaf 723362105) (.leaf 743142176))))))

theorem h7_2_3081 : Box.replay (testDisk 30) 7 2 5 p7_2_3081 b7_2_3081 = true := by decide +kernel


def p7_2_1541 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 454635471) (.leaf 486424371)) (.leaf 513316876)) (.split (.leaf 558246971) (.leaf 594617348))) (.split (.split (.leaf 623282026) (.leaf 647548053)) (.split (.leaf 669159743) (.leaf 689682946))))) (.leaf (.split (.split (.leaf 507545045) (.leaf 593483708)) (.split (.leaf 649301802) (.leaf 692147736))))) (.leaf (.split (.split (.leaf 523401178) (.leaf 608087930)) (.split (.leaf 662484588) (.split (.leaf 707406992) (.leaf 728826342))))))

theorem h7_2_1541 : Box.replay (testDisk 30) 7 2 5 p7_2_1541 b7_2_1541 = true := by decide +kernel


def p7_2_771 : Plan := (.split (.split (.leaf (.split (.split (.leaf 526659984) (.leaf 604578098)) (.split (.leaf 656690649) (.leaf 697392189)))) (.leaf (.split (.leaf 571678331) (.leaf 690460848)))) (.leaf (.split (.split (.split (.leaf 528885183) (.leaf 574217680)) (.leaf 610800960)) (.split (.split (.leaf 664313135) (.leaf 686632257)) (.split (.leaf 708169696) (.split (.leaf 728613484) (.leaf 737719447)))))))

theorem h7_2_771 : Box.replay (testDisk 30) 7 2 5 p7_2_771 b7_2_771 = true := by decide +kernel


def p7_2_386 : Plan := (.split (.leaf (.split (.split (.split (.leaf 427975790) (.leaf 487414460)) (.leaf 534142042)) (.split (.leaf 601576007) (.leaf 648658538)))) (.leaf (.split (.split (.split (.split (.leaf 407694980) (.leaf 441406178)) (.leaf 471200152)) (.leaf 519942107)) (.split (.leaf 590580373) (.leaf 638828905)))))

theorem h7_2_386 : Box.replay (testDisk 30) 7 2 5 p7_2_386 b7_2_386 = true := by decide +kernel

def p7_2_774 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 439144952) (.leaf 501333678)) (.leaf 547853068)) (.split (.leaf 614157152) (.leaf 661457262)))) (.leaf (.split (.split (.leaf 502789396) (.leaf 594190816)) (.split (.leaf 651732894) (.leaf 696568290))))) (.split (.leaf (.split (.split (.leaf 436023184) (.leaf 544876512)) (.leaf 612636886))) (.leaf (.split (.split (.leaf 477753162) (.leaf 576724539)) (.leaf 637788162)))))

theorem h7_2_774 : Box.replay (testDisk 30) 7 2 5 p7_2_774 b7_2_774 = true := by decide +kernel

def p7_2_775 : Plan := (.leaf (.split (.split (.split (.leaf 486377240) (.leaf 539633798)) (.leaf 580845432)) (.split (.leaf 641423727) (.split (.leaf 685958370) (.leaf 706053104)))))

theorem h7_2_775 : Box.replay (testDisk 30) 7 2 5 p7_2_775 b7_2_775 = true := by decide +kernel



end Borcea.DataRank.Replay
