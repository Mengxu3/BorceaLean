import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h20001 : check false 9 10 0 24 155648 245760 0 32768 (-65536) 65536 = true := by decide +kernel

theorem h2001000 : check false 9 10 0 22 65536 155648 32768 49152 (-65536) 0 = true := by decide +kernel

theorem h2001001 : check false 9 10 0 22 65536 155648 49152 65536 (-65536) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
