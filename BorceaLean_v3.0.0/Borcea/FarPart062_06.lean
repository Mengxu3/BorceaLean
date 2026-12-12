import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_39 : Plan := (.split (.split (.split (.split (.leaf (.split (.leaf 334927496) (.leaf 524943372))) (.leaf (.split (.split (.split (.leaf 278633388) (.leaf 354941660)) (.leaf 414332126)) (.leaf 497451272)))) (.leaf (.split (.leaf 495445196) (.leaf 630745139)))) (.leaf (.leaf 442900469))) (.split (.split (.split (.split (.leaf (.split (.leaf 272192556) (.leaf 483481038))) (.leaf (.leaf 443661510))) (.split (.leaf (.leaf 267176550)) (.leaf (.leaf 416532896)))) (.leaf (.leaf 395701390))) (.leaf (.split (.leaf 474334232) (.leaf 625996459)))))

theorem h6_2_39 : Box.replay (testDisk 30) 6 2 4 p6_2_39 b6_2_39 = true := by decide +kernel


def p6_2_10 : Plan := (.split (.split (.split (.split (.split (.leaf (.leaf 125621606)) (.leaf (.leaf 151507947))) (.split (.leaf (.leaf 123258454)) (.leaf (.leaf 161586830)))) (.leaf (.leaf 160361092))) (.split (.split (.split (.leaf (.leaf 267738968)) (.leaf (.split (.leaf 232495753) (.leaf 422543992)))) (.leaf (.leaf 406711088))) (.split (.split (.leaf (.leaf 215925594)) (.leaf (.leaf 443687426))) (.leaf (.leaf 367379720))))) (.split (.split (.leaf (.leaf 99928473)) (.leaf (.leaf 315340704))) (.split (.leaf (.leaf 126532848)) (.leaf (.leaf 323373213)))))

theorem h6_2_10 : Box.replay (testDisk 30) 6 2 4 p6_2_10 b6_2_10 = true := by decide +kernel

def p6_2_11 : Plan := (.split (.split (.leaf (.leaf 145458340)) (.split (.split (.leaf (.leaf 120701032)) (.leaf (.leaf 187859144))) (.split (.leaf (.leaf 111858548)) (.leaf (.leaf 151136170))))) (.split (.split (.split (.leaf (.leaf 216027904)) (.leaf (.leaf 473041090))) (.split (.leaf (.split (.leaf 192121920) (.leaf 406893908))) (.leaf (.leaf 465552208)))) (.leaf (.leaf 440805766))))

theorem h6_2_11 : Box.replay (testDisk 30) 6 2 4 p6_2_11 b6_2_11 = true := by decide +kernel


def p6_2_48 : Plan := (.leaf (.leaf 259418276))

theorem h6_2_48 : Box.replay (testDisk 30) 6 2 4 p6_2_48 b6_2_48 = true := by decide +kernel

def p6_2_98 : Plan := (.split (.split (.leaf (.leaf 306886352)) (.leaf (.split (.split (.split (.split (.leaf 242388240) (.leaf 287417360)) (.leaf 328604240)) (.leaf 394563856)) (.leaf 486880847)))) (.split (.leaf (.leaf 311322212)) (.leaf (.split (.split (.leaf 248688870) (.leaf 394475152)) (.leaf 486136496)))))

theorem h6_2_98 : Box.replay (testDisk 30) 6 2 4 p6_2_98 b6_2_98 = true := by decide +kernel

def p6_2_198 : Plan := (.split (.leaf (.leaf 207833966)) (.split (.split (.split (.leaf (.leaf 255182480)) (.leaf (.leaf 305658746))) (.leaf (.split (.split (.split (.split (.leaf 216368160) (.leaf 258806528)) (.leaf 298024968)) (.leaf 368588390)) (.leaf 465049208)))) (.leaf (.split (.split (.split (.split (.leaf 219899985) (.leaf 263397403)) (.leaf 302791712)) (.leaf 369985838)) (.leaf 465078798)))))

theorem h6_2_198 : Box.replay (testDisk 30) 6 2 4 p6_2_198 b6_2_198 = true := by decide +kernel

def p6_2_199 : Plan := (.split (.leaf (.leaf 214765751)) (.split (.leaf (.split (.split (.split (.leaf 211677328) (.leaf 292525778)) (.leaf 361291694)) (.leaf 460398047))) (.leaf (.split (.split (.split (.leaf 202640576) (.leaf 284458920)) (.leaf 354067486)) (.leaf 452403936)))))

theorem h6_2_199 : Box.replay (testDisk 30) 6 2 4 p6_2_199 b6_2_199 = true := by decide +kernel


def p6_2_25 : Plan := (.split (.leaf (.leaf 270197000)) (.split (.leaf (.split (.split (.leaf 253729374) (.leaf 395607636)) (.leaf 485977190))) (.split (.split (.leaf (.leaf 220773298)) (.leaf (.split (.split (.split (.split (.leaf 179514944) (.leaf 221973526)) (.leaf 260550151)) (.leaf 330596862)) (.leaf 437701658)))) (.split (.leaf (.leaf 226318726)) (.leaf (.split (.split (.split (.leaf 165008256) (.leaf 245351144)) (.leaf 314276232)) (.leaf 423113336)))))))

theorem h6_2_25 : Box.replay (testDisk 30) 6 2 4 p6_2_25 b6_2_25 = true := by decide +kernel



end Borcea.DataRank.Replay
