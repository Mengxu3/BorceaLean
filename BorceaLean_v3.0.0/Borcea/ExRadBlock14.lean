import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1001001 : check true 0 9 0 22 65536 155648 49152 65536 (-65536) 0 = true := by decide +kernel

theorem h100101 : check true 0 9 0 23 65536 155648 32768 65536 0 65536 = true := by decide +kernel

theorem h1001100 : check true 0 9 0 22 155648 245760 32768 49152 (-65536) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
