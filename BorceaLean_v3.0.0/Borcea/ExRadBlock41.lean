import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010011010 : check false 10 15 3 18 110592 133120 57344 65536 (-65536) (-32768) = true := by decide +kernel

theorem h300100110110 : check false 10 15 3 17 133120 155648 57344 65536 (-65536) (-49152) = true := by decide +kernel

theorem h300100110111 : check false 10 15 3 17 133120 155648 57344 65536 (-49152) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
