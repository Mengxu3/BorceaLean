import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001000 : check true 0 9 0 20 65536 110592 0 16384 0 32768 = true := by decide +kernel

theorem h100001001000 : check true 0 9 0 17 65536 88064 0 8192 32768 49152 = true := by decide +kernel

theorem h100001001001000 : check true 0 9 0 14 65536 76800 0 4096 49152 57344 = true := by decide +kernel

theorem h10000100100100100 : check true 0 9 0 12 65536 71168 0 2048 57344 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
