import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001001001001010 : check true 0 9 0 11 71168 76800 0 2048 57344 61440 = true := by decide +kernel

theorem h100001001001001011 : check true 0 9 0 11 71168 76800 0 2048 61440 65536 = true := by decide +kernel

theorem h1000010010010011 : check true 0 9 0 13 65536 76800 2048 4096 57344 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
