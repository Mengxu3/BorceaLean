import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h300100110001100101 : check false 10 15 3 11 110592 116224 55296 57344 (-45056) (-40960) = true := by decide +kernel

theorem h30010011000110011 : check false 10 15 3 12 116224 121856 55296 57344 (-49152) (-40960) = true := by decide +kernel

theorem h3001001100011010 : check false 10 15 3 13 110592 121856 53248 55296 (-40960) (-32768) = true := by decide +kernel

end Borcea.Exterior.Boundary
