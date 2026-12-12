import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1000010010110011 : check true 0 9 0 13 88064 99328 2048 4096 57344 65536 = true := by decide +kernel

theorem h10000100101101 : check true 0 9 0 15 99328 110592 0 4096 49152 65536 = true := by decide +kernel

theorem h1000010010111 : check true 0 9 0 16 88064 110592 4096 8192 49152 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
