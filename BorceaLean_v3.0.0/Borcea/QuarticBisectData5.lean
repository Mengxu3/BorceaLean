import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed13031 : verify 4 992 1808 48 = true := by decide +kernel
theorem confirmed13032 : verify 4 1040 1760 48 = true := by decide +kernel
theorem confirmed13033 : verify 4 1040 1808 48 = true := by decide +kernel
theorem confirmed1310 : verify 5 896 1856 96 = true := by decide +kernel
theorem confirmed1311 : verify 5 896 1952 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
