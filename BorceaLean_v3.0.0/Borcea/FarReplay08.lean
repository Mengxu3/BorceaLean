import Borcea.FarNearTree
import Borcea.FarRankCheck

/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.Far.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def plan8_2 : Plan :=
  (.split (.split (.split (.split (.leaf (.leaf 237203899)) (.split (.split (.split (.leaf (.leaf 293825154)) (.leaf (.split (.leaf 308530364) (.leaf 475285146)))) (.split (.leaf (.leaf 263480608)) (.leaf (.leaf 336706610)))) (.leaf (.leaf 328500450)))) (.split (.split (.split (.leaf (.leaf 152083544)) (.leaf (.split (.leaf 103464800) (.leaf 231688329)))) (.leaf (.leaf 230463380))) (.split (.split (.split (.leaf (.leaf 286556336)) (.leaf (.leaf 509001552))) (.leaf (.leaf 475507214))) (.leaf (.leaf 264013304))))) (.split (.leaf (.leaf 334777996)) (.split (.leaf (.leaf 239717828)) (.leaf (.leaf 218113099))))) (.split (.split (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 375346420) (.leaf 409643204)) (.leaf 440493520)) (.leaf 491267584)) (.leaf 566280606))) (.leaf (.split (.leaf 452751582) (.leaf 607328488)))) (.leaf (.split (.leaf 577669056) (.leaf 706200525)))) (.split (.leaf (.split (.split (.leaf 384128619) (.leaf 511597008)) (.leaf 588511548))) (.leaf (.split (.leaf 567746280) (.leaf 714977500))))) (.leaf (.leaf 545391590))) (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 330897184) (.leaf 378606148)) (.leaf 420544028)) (.leaf 485746336)) (.leaf 573885373))) (.leaf (.split (.split (.leaf 309710448) (.leaf 465386194)) (.leaf 558543933)))) (.leaf (.split (.split (.split (.leaf 458058997) (.leaf 552371488)) (.leaf 614182392)) (.split (.leaf 694295076) (.leaf 756802176))))) (.leaf (.leaf 522656098)))))

theorem ok8_2 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 8 2 (8-2) plan = true := by
  refine ⟨plan8_2, ?_⟩
  decide +kernel

def plan8_3 : Plan :=
  (.split (.split (.split (.leaf (.leaf 75351278)) (.split (.split (.leaf (.leaf 99981888)) (.leaf (.leaf 288359344))) (.leaf (.leaf 273471896)))) (.split (.split (.split (.leaf (.leaf 52909518)) (.split (.leaf (.leaf 82455184)) (.leaf (.leaf 43472716)))) (.split (.leaf (.leaf 364984442)) (.leaf (.split (.leaf 119554788) (.leaf 307351727))))) (.leaf (.leaf 72962700)))) (.split (.split (.split (.split (.split (.leaf (.leaf 56152076)) (.split (.split (.split (.leaf (.leaf 99552124)) (.leaf (.leaf 282549948))) (.leaf (.leaf 246453656))) (.split (.split (.leaf (.leaf 87078436)) (.leaf (.leaf 95236664))) (.split (.leaf (.leaf 77735584)) (.leaf (.leaf 369031296)))))) (.split (.split (.split (.leaf (.leaf 29796702)) (.leaf (.leaf 224335664))) (.split (.split (.leaf (.leaf 50807120)) (.leaf (.leaf 59982742))) (.split (.leaf (.leaf 41108832)) (.leaf (.leaf 351378620))))) (.leaf (.leaf 298258048)))) (.split (.split (.leaf (.leaf 80248077)) (.split (.split (.split (.leaf (.leaf 97636338)) (.leaf (.leaf 77955966))) (.split (.leaf (.leaf 60256616)) (.leaf (.leaf 177010836)))) (.split (.leaf (.split (.split (.split (.leaf 72700024) (.leaf 121101258)) (.leaf 165108046)) (.leaf 242710540))) (.split (.leaf (.leaf 58270010)) (.leaf (.split (.leaf 57564684) (.leaf 228115094))))))) (.split (.split (.split (.leaf (.leaf 29011232)) (.split (.leaf (.leaf 26569712)) (.leaf (.leaf 150567551)))) (.split (.leaf (.leaf 39541351)) (.split (.leaf (.leaf 21337037)) (.leaf (.leaf 21386894))))) (.split (.leaf (.leaf 87488241)) (.split (.split (.leaf (.leaf 39626360)) (.leaf (.leaf 295598518))) (.leaf (.leaf 263227168))))))) (.split (.leaf (.leaf 303680986)) (.split (.split (.split (.split (.leaf (.leaf 157259312)) (.leaf (.leaf 422144115))) (.split (.split (.split (.leaf (.split (.leaf 84832299) (.leaf 288442708))) (.leaf (.split (.split (.leaf 76666146) (.leaf 188128296)) (.leaf 278501561)))) (.leaf (.leaf 312140312))) (.leaf (.leaf 281182096)))) (.leaf (.leaf 447373796))) (.leaf (.leaf 440939481))))) (.split (.leaf (.leaf 271475024)) (.split (.split (.split (.leaf (.leaf 58515254)) (.split (.split (.split (.leaf (.leaf 19746002)) (.leaf (.leaf 7953620))) (.leaf (.leaf 274825678))) (.leaf (.leaf 239459172)))) (.leaf (.leaf 431358583))) (.leaf (.leaf 417881158))))))

theorem ok8_3 :
    ∃ plan : Plan, Box.check_plan (testDisk 30) 8 3 (8-3) plan = true := by
  refine ⟨plan8_3, ?_⟩
  decide +kernel

end Borcea.Far.Replay
