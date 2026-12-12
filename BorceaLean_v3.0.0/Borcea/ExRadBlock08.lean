import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001001100 : check true 0 9 0 17 65536 88064 8192 16384 32768 49152 = true := by decide +kernel

theorem h1000010011010 : check true 0 9 0 16 65536 88064 8192 12288 49152 65536 = true := by decide +kernel

theorem h1000010011011 : check true 0 9 0 16 65536 88064 12288 16384 49152 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
