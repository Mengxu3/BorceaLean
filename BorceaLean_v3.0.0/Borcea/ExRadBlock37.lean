import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001100011000 : check false 10 15 3 13 110592 121856 53248 55296 (-49152) (-40960) = true := by decide +kernel

theorem h300100110001100100 : check false 10 15 3 11 110592 116224 55296 57344 (-49152) (-45056) = true := by decide +kernel

end Borcea.Exterior.Boundary
