import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h101 : check true 0 9 0 26 245760 425984 0 65536 (-65536) 65536 = true := by decide +kernel

theorem h11 : check true 0 9 0 27 425984 786432 0 65536 (-65536) 65536 = true := by decide +kernel

theorem h200000 : check false 9 10 0 23 65536 155648 0 32768 (-65536) 0 = true := by decide +kernel

theorem h200001 : check false 9 10 0 23 65536 155648 0 32768 0 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
