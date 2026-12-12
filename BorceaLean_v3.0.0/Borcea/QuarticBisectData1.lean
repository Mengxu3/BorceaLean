import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed0331 : verify 5 1088 1184 96 = true := by decide +kernel
theorem confirmed0332 : verify 5 1184 1088 96 = true := by decide +kernel
theorem confirmed0333 : verify 5 1184 1184 96 = true := by decide +kernel
theorem confirmed10 : verify 7 512 1280 384 = true := by decide +kernel
theorem confirmed11 : verify 7 512 1664 384 = true := by decide +kernel
theorem confirmed1200 : verify 5 896 1280 96 = true := by decide +kernel
theorem confirmed1201 : verify 5 896 1376 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
