import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001001011000 : check true 0 9 0 14 88064 99328 0 4096 49152 57344 = true := by decide +kernel

theorem h10000100101100100 : check true 0 9 0 12 88064 93696 0 2048 57344 65536 = true := by decide +kernel

theorem h10000100101100101 : check true 0 9 0 12 93696 99328 0 2048 57344 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
