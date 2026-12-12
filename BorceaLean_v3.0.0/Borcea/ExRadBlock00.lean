import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1000000 : check true 0 9 0 22 65536 155648 0 16384 (-65536) 0 = true := by decide +kernel

theorem h10000010 : check true 0 9 0 21 65536 110592 16384 32768 (-65536) 0 = true := by decide +kernel

theorem h10000011 : check true 0 9 0 21 110592 155648 16384 32768 (-65536) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
