import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100001001001011010 : check true 0 9 0 11 82432 88064 0 2048 57344 61440 = true := by decide +kernel

theorem h1000010010010110110 : check true 0 9 0 10 82432 88064 0 1024 61440 65536 = true := by decide +kernel

theorem h1000010010010110111 : check true 0 9 0 10 82432 88064 1024 2048 61440 65536 = true := by decide +kernel

theorem h1000010010010111 : check true 0 9 0 13 76800 88064 2048 4096 57344 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
