import Borcea.QuarticBisectCode

namespace Borcea.Small.QuarticBisect
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem confirmed1312 : verify 5 992 1856 96 = true := by decide +kernel
theorem confirmed1313 : verify 5 992 1952 96 = true := by decide +kernel

end Borcea.Small.QuarticBisect
