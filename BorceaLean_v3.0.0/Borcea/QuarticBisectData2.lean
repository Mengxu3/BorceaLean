import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed1202 : verify 5 992 1280 96 = true := by decide +kernel
theorem confirmed1203 : verify 5 992 1376 96 = true := by decide +kernel
theorem confirmed1210 : verify 5 896 1472 96 = true := by decide +kernel
theorem confirmed1211 : verify 5 896 1568 96 = true := by decide +kernel
theorem confirmed1212 : verify 5 992 1472 96 = true := by decide +kernel
theorem confirmed1213 : verify 5 992 1568 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
