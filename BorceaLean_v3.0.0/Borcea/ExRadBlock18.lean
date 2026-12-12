import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h10011011010011 : check true 0 9 0 15 211968 223232 61440 65536 (-65536) (-49152) = true := by decide +kernel

theorem h100110110101 : check true 0 9 0 17 200704 223232 57344 65536 (-49152) (-32768) = true := by decide +kernel

theorem h10011011011 : check true 0 9 0 18 223232 245760 57344 65536 (-65536) (-32768) = true := by decide +kernel

theorem h100110111 : check true 0 9 0 20 200704 245760 49152 65536 (-32768) 0 = true := by decide +kernel

theorem h100111 : check true 0 9 0 23 155648 245760 32768 65536 0 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
