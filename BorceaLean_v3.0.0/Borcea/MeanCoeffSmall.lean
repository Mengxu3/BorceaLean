import Borcea.MeanCoeff
import Borcea.TailCoeff

/-!
# The constant coefficient correction in degrees four to six

Schoenberg's estimate replaces the cubic and quartic coefficients
for m = 5 by 0.354 and 9/16 respectively.
-/
namespace Borcea
open Real
noncomputable section

def smallE (m : ℕ) (R : ℝ) : ℝ :=
  let s := (1-R^2)/R^2
  2*(1/R-1)^2 + (if m = 3 then 1 else if m = 4 then 58/100 else 354/1000)*s*√s +
    (if m = 3 then 0 else if m = 4 then s^2 else (9/16)*s^2 + s^2*√s)

end
end Borcea
