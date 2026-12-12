import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010010001100 : check false 10 15 3 15 88064 99328 49152 53248 (-49152) (-32768) = true := by decide +kernel

theorem h300100100011010 : check false 10 15 3 14 99328 110592 49152 53248 (-49152) (-40960) = true := by decide +kernel

theorem h300100100011011 : check false 10 15 3 14 99328 110592 49152 53248 (-40960) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
