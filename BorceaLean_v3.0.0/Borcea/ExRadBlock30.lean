import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001001 : check false 10 15 3 19 65536 110592 57344 65536 (-65536) (-32768) = true := by decide +kernel

theorem h30010010100 : check false 10 15 3 18 65536 88064 49152 57344 (-32768) 0 = true := by decide +kernel

theorem h30010010101000 : check false 10 15 3 15 88064 99328 49152 53248 (-32768) (-16384) = true := by decide +kernel

theorem h30010010101001 : check false 10 15 3 15 99328 110592 49152 53248 (-32768) (-16384) = true := by decide +kernel

theorem h30010010101010 : check false 10 15 3 15 88064 99328 53248 57344 (-32768) (-16384) = true := by decide +kernel

theorem h300100101010110 : check false 10 15 3 14 99328 110592 53248 57344 (-32768) (-24576) = true := by decide +kernel

end Borcea.Exterior.Boundary
