import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1000011000 : check true 0 9 0 19 65536 110592 16384 24576 0 32768 = true := by decide +kernel

theorem h1000011001 : check true 0 9 0 19 65536 110592 24576 32768 0 32768 = true := by decide +kernel

theorem h100001101000 : check true 0 9 0 17 65536 88064 16384 24576 32768 49152 = true := by decide +kernel

end Borcea.Exterior.Boundary
