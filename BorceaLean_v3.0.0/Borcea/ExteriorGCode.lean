import Borcea.ExteriorBCode

/-! Rational lower bounds on a box for the exterior product. -/

namespace Borcea.Exterior

def Gtail (y T : Rat) : Rat :=
  if 1 ≤ y then if T ≤ 3/10 then 55/100*y-26/100 else y/4 else 0

def Gsplit (y Y t : Rat) : Rat :=
  3*y^2/(24+8*(1-t)*Y-3*t*y^2) + 27*y^2/(72+56*(1-t)*Y-45*t*y^2)

def G (y Y t T b B : Rat) : Rat :=
  let d := 1-Y*T
  if d ≤ 0 then Gtail y T else
    let g := max (Gtail y T) (b*y*d/(1+Y))
    let u0 := y*d/(1+Y)^2
    let v0 := T*(bhi Y T - Y/(1+Y))
    if v0 ≤ 2*u0 then
      let w := min (2*blo y t - Y/d) (u0-v0)
      max g (Gsplit y Y t + min (w*b) (w*B))
    else g

end Borcea.Exterior
