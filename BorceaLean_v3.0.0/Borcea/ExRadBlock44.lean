import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010100001 : check false 10 15 3 18 88064 110592 32768 40960 0 32768 = true := by decide +kernel

theorem h3001010001 : check false 10 15 3 19 65536 110592 40960 49152 0 32768 = true := by decide +kernel

theorem h300101001 : check false 10 15 3 20 65536 110592 32768 49152 32768 65536 = true := by decide +kernel

end Borcea.Exterior.Boundary
