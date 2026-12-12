import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h201 : check false 9 10 0 26 245760 425984 0 65536 (-65536) 65536 = true := by decide +kernel

theorem h21 : check false 9 10 0 27 425984 786432 0 65536 (-65536) 65536 = true := by decide +kernel

theorem h300000 : check false 10 15 3 23 65536 155648 0 32768 (-65536) 0 = true := by decide +kernel

theorem h3000010 : check false 10 15 3 22 65536 155648 0 16384 0 65536 = true := by decide +kernel

theorem h300001100 : check false 10 15 3 20 65536 110592 16384 32768 0 32768 = true := by decide +kernel

end Borcea.Exterior.Boundary
