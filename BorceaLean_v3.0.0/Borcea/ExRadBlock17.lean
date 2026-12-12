import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1001101100 : check true 0 9 0 19 200704 245760 49152 57344 (-65536) (-32768) = true := by decide +kernel

theorem h1001101101000 : check true 0 9 0 16 200704 223232 57344 61440 (-65536) (-49152) = true := by decide +kernel

theorem h10011011010010 : check true 0 9 0 15 200704 211968 61440 65536 (-65536) (-49152) = true := by decide +kernel

end Borcea.Exterior.Boundary
