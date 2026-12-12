import Borcea.FarBoxes073
/-! Explicit subdivisions for the finite separator estimate. -/
namespace Borcea.DataRank.Replay
open FiniteSplit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p7_3_4 : Plan := (.split (.leaf (.leaf 71558182)) (.split (.split (.leaf (.leaf 48742980)) (.leaf (.split (.split (.split (.split (.leaf 35293204) (.leaf 48913746)) (.leaf 61333049)) (.leaf 86737030)) (.leaf 131535217)))) (.leaf (.leaf 142560431))))

theorem h7_3_4 : Box.replay (testDisk 30) 7 3 4 p7_3_4 b7_3_4 = true := by decide +kernel

def p7_3_5 : Plan := (.split (.split (.split (.leaf (.leaf 33372534)) (.leaf (.leaf 90638440))) (.split (.split (.leaf (.leaf 43566596)) (.split (.split (.leaf (.leaf 53352029)) (.leaf (.leaf 160413536))) (.split (.leaf (.leaf 50309304)) (.leaf (.leaf 80780008))))) (.split (.split (.leaf (.leaf 153327563)) (.split (.leaf (.leaf 85183532)) (.leaf (.leaf 274583236)))) (.leaf (.leaf 262952976))))) (.split (.leaf (.leaf 204877286)) (.split (.leaf (.leaf 38919064)) (.leaf (.leaf 255845908)))))

theorem h7_3_5 : Box.replay (testDisk 30) 7 3 4 p7_3_5 b7_3_5 = true := by decide +kernel


def p7_3_48 : Plan := (.split (.split (.leaf (.leaf 36862706)) (.split (.split (.split (.leaf (.leaf 65052178)) (.leaf (.leaf 68392459))) (.split (.leaf (.leaf 60804912)) (.leaf (.leaf 61630695)))) (.split (.leaf (.leaf 107414294)) (.split (.leaf (.leaf 55220266)) (.leaf (.leaf 214075049)))))) (.split (.leaf (.leaf 50896429)) (.split (.split (.split (.leaf (.leaf 67234374)) (.leaf (.leaf 60882880))) (.leaf (.leaf 51829746))) (.split (.split (.leaf (.leaf 50849663)) (.leaf (.leaf 144378436))) (.split (.leaf (.leaf 50000500)) (.leaf (.leaf 54555279)))))))

theorem h7_3_48 : Box.replay (testDisk 30) 7 3 4 p7_3_48 b7_3_48 = true := by decide +kernel

def p7_3_49 : Plan := (.split (.split (.leaf (.leaf 15150851)) (.leaf (.leaf 215662344))) (.split (.split (.leaf (.leaf 15517148)) (.split (.leaf (.leaf 47962224)) (.leaf (.leaf 13629484)))) (.leaf (.leaf 59396059))))

theorem h7_3_49 : Box.replay (testDisk 30) 7 3 4 p7_3_49 b7_3_49 = true := by decide +kernel


def p7_3_25 : Plan := (.split (.split (.leaf (.split (.leaf 129786219) (.leaf 307821470))) (.leaf (.leaf 308919345))) (.split (.split (.split (.split (.split (.leaf (.leaf 94460880)) (.leaf (.leaf 251193572))) (.leaf (.leaf 233794150))) (.split (.split (.leaf (.split (.split (.leaf 57296508) (.leaf 139345490)) (.leaf 209882208))) (.leaf (.leaf 191374431))) (.leaf (.leaf 169320109)))) (.leaf (.leaf 271685866))) (.leaf (.leaf 268169707))))

theorem h7_3_25 : Box.replay (testDisk 30) 7 3 4 p7_3_25 b7_3_25 = true := by decide +kernel


def p7_3_208 : Plan := (.leaf (.leaf 49945044))

theorem h7_3_208 : Box.replay (testDisk 30) 7 3 4 p7_3_208 b7_3_208 = true := by decide +kernel

def p7_3_418 : Plan := (.split (.split (.leaf (.leaf 58196183)) (.split (.split (.split (.leaf (.leaf 65456122)) (.leaf (.leaf 109573072))) (.split (.leaf (.leaf 65419482)) (.leaf (.leaf 66355548)))) (.split (.leaf (.leaf 93937334)) (.split (.leaf (.leaf 62734764)) (.leaf (.leaf 185627176)))))) (.split (.leaf (.leaf 63569239)) (.split (.split (.split (.leaf (.leaf 68089992)) (.leaf (.split (.leaf 61778813) (.leaf 220239956)))) (.split (.leaf (.leaf 70760502)) (.leaf (.split (.leaf 60830248) (.leaf 216487006))))) (.split (.split (.leaf (.leaf 61778813)) (.leaf (.leaf 146681339))) (.split (.leaf (.leaf 57162544)) (.leaf (.leaf 101878936)))))))

theorem h7_3_418 : Box.replay (testDisk 30) 7 3 4 p7_3_418 b7_3_418 = true := by decide +kernel


end Borcea.DataRank.Replay
