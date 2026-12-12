import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed132 : verify 6 1088 1664 192 = true := by decide +kernel
theorem confirmed133 : verify 6 1088 1856 192 = true := by decide +kernel
theorem confirmed20 : verify 7 1280 512 384 = true := by decide +kernel
theorem confirmed210 : verify 6 1280 896 192 = true := by decide +kernel

end Borcea.Small.QuarticBisect
