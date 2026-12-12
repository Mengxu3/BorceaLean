import Borcea.FarBoxes062
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p6_2_269 : Plan := (.split (.leaf (.split (.split (.leaf 180805992) (.leaf 276526296)) (.leaf 347844407))) (.leaf (.split (.leaf 322520332) (.leaf 480720528))))

theorem h6_2_269 : Box.replay (testDisk 30) 6 2 4 p6_2_269 b6_2_269 = true := by decide +kernel


def p6_2_135 : Plan := (.split (.split (.leaf (.leaf 283062949)) (.leaf (.split (.split (.split (.leaf 243872598) (.leaf 315164104)) (.leaf 370449088)) (.leaf 451617670)))) (.split (.leaf (.leaf 229420019)) (.leaf (.split (.leaf 248077450) (.leaf 449917473)))))

theorem h6_2_135 : Box.replay (testDisk 30) 6 2 4 p6_2_135 b6_2_135 = true := by decide +kernel


def p6_2_17 : Plan := (.split (.split (.leaf (.leaf 369464068)) (.leaf (.split (.leaf 284546254) (.leaf 475937008)))) (.split (.leaf (.leaf 278441568)) (.split (.split (.leaf (.split (.split (.leaf 243102320) (.leaf 367388112)) (.leaf 448660890))) (.split (.leaf (.leaf 237612159)) (.leaf (.split (.leaf 233925696) (.leaf 439816064))))) (.split (.leaf (.split (.leaf 250350416) (.leaf 450682111))) (.leaf (.split (.split (.leaf 200440062) (.leaf 328971956)) (.leaf 419250089)))))))

theorem h6_2_17 : Box.replay (testDisk 30) 6 2 4 p6_2_17 b6_2_17 = true := by decide +kernel


def p6_2_18432 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 294026931) (.leaf 350762000)) (.leaf 396987480)) (.leaf 471306954))) (.split (.leaf (.split (.split (.split (.split (.leaf 301269059) (.leaf 331910720)) (.leaf 359638176)) (.leaf 407774633)) (.leaf 482564251))) (.leaf (.split (.split (.split (.leaf 300636105) (.leaf 359520761)) (.leaf 407237262)) (.leaf 482335076))))) (.leaf (.split (.leaf 346938878) (.leaf 522972845))))

theorem h6_2_18432 : Box.replay (testDisk 30) 6 2 4 p6_2_18432 b6_2_18432 = true := by decide +kernel

def p6_2_18433 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 293014973) (.leaf 349995280)) (.leaf 396787433)) (.leaf 471667045))) (.leaf (.split (.split (.split (.split (.leaf 294925430) (.leaf 326455594)) (.leaf 354113024)) (.leaf 403154480)) (.leaf 479508965)))) (.leaf (.split (.leaf 337819304) (.leaf 516901383))))

theorem h6_2_18433 : Box.replay (testDisk 30) 6 2 4 p6_2_18433 b6_2_18433 = true := by decide +kernel


def p6_2_147472 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 305765804) (.leaf 364535452)) (.leaf 413468791)) (.leaf 489189780))) (.leaf (.split (.split (.split (.split (.leaf 304245468) (.leaf 337766760)) (.leaf 365073137)) (.leaf 414874928)) (.leaf 491864425)))) (.leaf (.split (.split (.leaf 346477981) (.leaf 455002257)) (.leaf 527216030))))

theorem h6_2_147472 : Box.replay (testDisk 30) 6 2 4 p6_2_147472 b6_2_147472 = true := by decide +kernel

def p6_2_147473 : Plan := (.split (.split (.leaf (.split (.split (.split (.leaf 304245468) (.leaf 363548261)) (.leaf 413498054)) (.leaf 488880620))) (.leaf (.split (.split (.split (.leaf 308641296) (.leaf 369310962)) (.leaf 418950815)) (.leaf 493848256)))) (.leaf (.split (.split (.leaf 341928120) (.leaf 451491648)) (.leaf 524222882))))

theorem h6_2_147473 : Box.replay (testDisk 30) 6 2 4 p6_2_147473 b6_2_147473 = true := by decide +kernel


def p6_2_73737 : Plan := (.split (.split (.split (.leaf (.split (.split (.split (.split (.leaf 308641296) (.leaf 341405824)) (.leaf 370844172)) (.leaf 420315450)) (.leaf 496813625))) (.leaf (.split (.split (.split (.leaf 326142312) (.leaf 385475412)) (.leaf 433727951)) (.leaf 509598558)))) (.leaf (.split (.split (.leaf 345556187) (.leaf 456492434)) (.leaf 530188826)))) (.leaf (.split (.split (.split (.split (.leaf 321062680) (.leaf 351463360)) (.leaf 380373544)) (.leaf 430414648)) (.leaf 506242686))))

theorem h6_2_73737 : Box.replay (testDisk 30) 6 2 4 p6_2_73737 b6_2_73737 = true := by decide +kernel


def p6_2_36869 : Plan := (.leaf (.split (.split (.split (.leaf 335276094) (.leaf 401396036)) (.leaf 449977712)) (.leaf 526474553)))

theorem h6_2_36869 : Box.replay (testDisk 30) 6 2 4 p6_2_36869 b6_2_36869 = true := by decide +kernel


def p6_2_18435 : Plan := (.split (.split (.leaf (.split (.split (.split (.split (.leaf 303126128) (.leaf 334481877)) (.leaf 362668656)) (.leaf 412794720)) (.leaf 490202902))) (.leaf (.split (.split (.leaf 339860582) (.leaf 444706236)) (.leaf 516818084)))) (.leaf (.split (.split (.split (.leaf 333872848) (.leaf 398177935)) (.leaf 448956224)) (.leaf 523714160))))

theorem h6_2_18435 : Box.replay (testDisk 30) 6 2 4 p6_2_18435 b6_2_18435 = true := by decide +kernel



end Borcea.DataRank.Replay
