import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h100110100000 : check true 0 9 0 17 155648 178176 49152 57344 (-65536) (-49152) = true := by decide +kernel

theorem h100110100001 : check true 0 9 0 17 155648 178176 49152 57344 (-49152) (-32768) = true := by decide +kernel

theorem h100110100010 : check true 0 9 0 17 178176 200704 49152 57344 (-65536) (-49152) = true := by decide +kernel

end Borcea.Exterior.Boundary
