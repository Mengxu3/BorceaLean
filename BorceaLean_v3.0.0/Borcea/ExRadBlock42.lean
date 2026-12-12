import Borcea.ExRadCode
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h3001001110000 : check false 10 15 3 16 110592 133120 49152 53248 (-32768) (-16384) = true := by decide +kernel

theorem h30010011100010 : check false 10 15 3 15 110592 121856 53248 57344 (-32768) (-16384) = true := by decide +kernel

end Borcea.Exterior.Boundary
