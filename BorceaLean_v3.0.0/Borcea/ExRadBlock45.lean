import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010101 : check false 10 15 3 21 110592 155648 32768 49152 0 65536 = true := by decide +kernel

theorem h3001011 : check false 10 15 3 22 65536 155648 49152 65536 0 65536 = true := by decide +kernel

theorem h30011 : check false 10 15 3 24 155648 245760 32768 65536 (-65536) 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
