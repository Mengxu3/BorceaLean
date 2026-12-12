import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001001001010 : check true 0 9 0 14 76800 88064 0 4096 49152 57344 = true := by decide +kernel

theorem h100001001001011000 : check true 0 9 0 11 76800 82432 0 2048 57344 61440 = true := by decide +kernel

theorem h1000010010010110010 : check true 0 9 0 10 76800 82432 0 1024 61440 65536 = true := by decide +kernel

theorem h1000010010010110011 : check true 0 9 0 10 76800 82432 1024 2048 61440 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
