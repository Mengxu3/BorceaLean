import Borcea.CentralPlaneCode
import Borcea.CriticalRowIntervals

namespace Borcea.Central

def Plane.Good (p : Plane) : Prop :=
  CriticalRow ((p.A:ℝ)/100) ((p.Y:ℝ)/100) ((p.u:ℝ)/100000000)
    ((p.c:ℝ)/100000000) ((p.v:ℝ)/100000000)

end Borcea.Central
