import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h30010010001110 : check false 10 15 3 15 88064 99328 53248 57344 (-49152) (-32768) = true := by decide +kernel

theorem h3001001000111100 : check false 10 15 3 13 99328 110592 53248 55296 (-49152) (-40960) = true := by decide +kernel

theorem h3001001000111101 : check false 10 15 3 13 99328 110592 55296 57344 (-49152) (-40960) = true := by decide +kernel

theorem h300100100011111 : check false 10 15 3 14 99328 110592 53248 57344 (-40960) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
