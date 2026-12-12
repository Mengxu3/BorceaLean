import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h10000100111 : check true 0 9 0 18 88064 110592 8192 16384 32768 65536 = true := by decide +kernel

theorem h10000101 : check true 0 9 0 21 110592 155648 0 16384 0 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
