import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed1220 : verify 5 1088 1280 96 = true := by decide +kernel
theorem confirmed1221 : verify 5 1088 1376 96 = true := by decide +kernel
theorem confirmed1222 : verify 5 1184 1280 96 = true := by decide +kernel
theorem confirmed1223 : verify 5 1184 1376 96 = true := by decide +kernel
theorem confirmed1230 : verify 5 1088 1472 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
