import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001100001110 : check false 10 15 3 13 121856 133120 53248 55296 (-57344) (-49152) = true := by decide +kernel

theorem h3001001100001111 : check false 10 15 3 13 121856 133120 55296 57344 (-57344) (-49152) = true := by decide +kernel

theorem h3001001100010 : check false 10 15 3 16 110592 133120 49152 53248 (-49152) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
