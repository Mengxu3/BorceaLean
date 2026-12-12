import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h10000111 : check true 0 9 0 21 110592 155648 16384 32768 0 65536 = true := by decide +kernel

theorem h10001 : check true 0 9 0 24 155648 245760 0 32768 (-65536) 65536 = true := by decide +kernel

theorem h10010000 : check true 0 9 0 21 65536 110592 32768 49152 (-65536) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
