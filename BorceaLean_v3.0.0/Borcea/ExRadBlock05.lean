import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h10000100100110 : check true 0 9 0 15 65536 76800 4096 8192 49152 65536 = true := by decide +kernel

theorem h10000100100111 : check true 0 9 0 15 76800 88064 4096 8192 49152 65536 = true := by decide +kernel

theorem h100001001010 : check true 0 9 0 17 88064 110592 0 8192 32768 49152 = true := by decide +kernel

end Borcea.Exterior.Boundary
