import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed1231 : verify 5 1088 1568 96 = true := by decide +kernel
theorem confirmed1232 : verify 5 1184 1472 96 = true := by decide +kernel
theorem confirmed1233 : verify 5 1184 1568 96 = true := by decide +kernel
theorem confirmed1300 : verify 5 896 1664 96 = true := by decide +kernel
theorem confirmed1301 : verify 5 896 1760 96 = true := by decide +kernel
theorem confirmed1302 : verify 5 992 1664 96 = true := by decide +kernel
theorem confirmed13030 : verify 4 992 1760 48 = true := by decide +kernel

end Borcea.Small.QuarticBisect
