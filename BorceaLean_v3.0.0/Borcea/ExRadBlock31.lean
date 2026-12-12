import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h300100101010111 : check false 10 15 3 14 99328 110592 53248 57344 (-24576) (-16384) = true := by decide +kernel

theorem h300100101011 : check false 10 15 3 17 88064 110592 49152 57344 (-16384) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
