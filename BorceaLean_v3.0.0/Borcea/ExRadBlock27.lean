import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010010001010 : check false 10 15 3 15 88064 99328 53248 57344 (-65536) (-49152) = true := by decide +kernel

theorem h300100100010110 : check false 10 15 3 14 99328 110592 53248 57344 (-65536) (-57344) = true := by decide +kernel

theorem h300100100010111 : check false 10 15 3 14 99328 110592 53248 57344 (-57344) (-49152) = true := by decide +kernel

end Borcea.Exterior.Boundary
