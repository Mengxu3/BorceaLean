import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h300100110010 : check false 10 15 3 17 133120 155648 49152 57344 (-65536) (-49152) = true := by decide +kernel

theorem h300100110011 : check false 10 15 3 17 133120 155648 49152 57344 (-49152) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
