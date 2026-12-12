import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed211 : verify 6 1280 1088 192 = true := by decide +kernel
theorem confirmed212 : verify 6 1472 896 192 = true := by decide +kernel
theorem confirmed213 : verify 6 1472 1088 192 = true := by decide +kernel
theorem confirmed22 : verify 7 1664 512 384 = true := by decide +kernel
theorem confirmed23 : verify 7 1664 896 384 = true := by decide +kernel
theorem confirmed3 : verify 8 1280 1280 768 = true := by decide +kernel

end Borcea.Small.QuarticBisect
