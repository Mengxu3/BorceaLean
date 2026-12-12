import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h300100001110 : check false 10 15 3 17 88064 110592 40960 49152 (-32768) (-16384) = true := by decide +kernel

theorem h300100001111 : check false 10 15 3 17 88064 110592 40960 49152 (-16384) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
