import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100100010 : check true 0 9 0 20 110592 155648 32768 49152 (-65536) (-32768) = true := by decide +kernel

theorem h100100011 : check true 0 9 0 20 110592 155648 32768 49152 (-32768) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
