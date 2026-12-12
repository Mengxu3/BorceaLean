import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h301 : check false 10 15 3 26 245760 425984 0 65536 (-65536) 65536 = true := by decide +kernel

theorem h31 : check false 10 15 3 27 425984 786432 0 65536 (-65536) 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
