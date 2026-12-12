import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h300001101 : check false 10 15 3 20 65536 110592 16384 32768 32768 65536 = true := by decide +kernel

theorem h30000111 : check false 10 15 3 21 110592 155648 16384 32768 0 65536 = true := by decide +kernel

theorem h30001 : check false 10 15 3 24 155648 245760 0 32768 (-65536) 65536 = true := by decide +kernel

theorem h3001000000 : check false 10 15 3 19 65536 110592 32768 40960 (-65536) (-32768) = true := by decide +kernel

theorem h30010000010 : check false 10 15 3 18 65536 88064 40960 49152 (-65536) (-32768) = true := by decide +kernel

theorem h30010000011 : check false 10 15 3 18 88064 110592 40960 49152 (-65536) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
