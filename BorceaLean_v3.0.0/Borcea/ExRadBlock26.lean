import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010001 : check false 10 15 3 21 110592 155648 32768 49152 (-65536) 0 = true := by decide +kernel

theorem h30010010000 : check false 10 15 3 18 65536 88064 49152 57344 (-65536) (-32768) = true := by decide +kernel

theorem h3001001000100 : check false 10 15 3 16 88064 110592 49152 53248 (-65536) (-49152) = true := by decide +kernel

end Borcea.Exterior.Boundary
