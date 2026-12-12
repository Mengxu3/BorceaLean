import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001100001100 : check false 10 15 3 13 121856 133120 53248 55296 (-65536) (-57344) = true := by decide +kernel

theorem h30010011000011010 : check false 10 15 3 12 121856 127488 55296 57344 (-65536) (-57344) = true := by decide +kernel

theorem h30010011000011011 : check false 10 15 3 12 127488 133120 55296 57344 (-65536) (-57344) = true := by decide +kernel

end Borcea.Exterior.Boundary
