import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010000100 : check false 10 15 3 18 65536 88064 32768 40960 (-32768) 0 = true := by decide +kernel

theorem h30010000101 : check false 10 15 3 18 88064 110592 32768 40960 (-32768) 0 = true := by decide +kernel

theorem h30010000110 : check false 10 15 3 18 65536 88064 40960 49152 (-32768) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
