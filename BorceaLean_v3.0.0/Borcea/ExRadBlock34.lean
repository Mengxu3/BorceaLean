import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010011000010110 : check false 10 15 3 12 110592 116224 55296 57344 (-57344) (-49152) = true := by decide +kernel

theorem h30010011000010111 : check false 10 15 3 12 116224 121856 55296 57344 (-57344) (-49152) = true := by decide +kernel

end Borcea.Exterior.Boundary
