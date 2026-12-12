import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100110100011 : check true 0 9 0 17 178176 200704 49152 57344 (-49152) (-32768) = true := by decide +kernel

theorem h1001101001 : check true 0 9 0 19 155648 200704 57344 65536 (-65536) (-32768) = true := by decide +kernel

theorem h100110101 : check true 0 9 0 20 155648 200704 49152 65536 (-32768) 0 = true := by decide +kernel

end Borcea.Exterior.Boundary
