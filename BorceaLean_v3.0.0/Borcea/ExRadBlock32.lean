import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001011 : check false 10 15 3 19 65536 110592 57344 65536 (-32768) 0 = true := by decide +kernel

theorem h3001001100000 : check false 10 15 3 16 110592 133120 49152 53248 (-65536) (-49152) = true := by decide +kernel

theorem h3001001100001000 : check false 10 15 3 13 110592 121856 53248 55296 (-65536) (-57344) = true := by decide +kernel

theorem h30010011000010010 : check false 10 15 3 12 110592 116224 55296 57344 (-65536) (-57344) = true := by decide +kernel

end Borcea.Exterior.Boundary
