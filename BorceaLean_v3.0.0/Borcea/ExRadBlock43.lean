import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010011100011 : check false 10 15 3 15 121856 133120 53248 57344 (-32768) (-16384) = true := by decide +kernel

theorem h300100111001 : check false 10 15 3 17 110592 133120 49152 57344 (-16384) 0 = true := by decide +kernel

theorem h30010011101 : check false 10 15 3 18 133120 155648 49152 57344 (-32768) 0 = true := by decide +kernel

theorem h3001001111 : check false 10 15 3 19 110592 155648 57344 65536 (-32768) 0 = true := by decide +kernel

theorem h30010100000 : check false 10 15 3 18 65536 88064 32768 40960 0 32768 = true := by decide +kernel

end Borcea.Exterior.Boundary
