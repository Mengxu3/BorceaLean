import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001101001 : check true 0 9 0 17 65536 88064 16384 24576 49152 65536 = true := by decide +kernel

theorem h10000110101 : check true 0 9 0 18 88064 110592 16384 24576 32768 65536 = true := by decide +kernel

theorem h1000011011 : check true 0 9 0 19 65536 110592 24576 32768 32768 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
