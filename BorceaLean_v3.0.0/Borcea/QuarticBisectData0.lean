import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed00 : verify 7 512 512 384 = true := by decide +kernel
theorem confirmed01 : verify 7 512 896 384 = true := by decide +kernel
theorem confirmed02 : verify 7 896 512 384 = true := by decide +kernel
theorem confirmed030 : verify 6 896 896 192 = true := by decide +kernel
theorem confirmed031 : verify 6 896 1088 192 = true := by decide +kernel
theorem confirmed032 : verify 6 1088 896 192 = true := by decide +kernel
theorem confirmed0330 : verify 5 1088 1088 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
