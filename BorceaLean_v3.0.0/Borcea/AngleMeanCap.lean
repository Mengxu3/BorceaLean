/-! Upper bound on the real mean of the reflected zero reciprocals.
It is half the corresponding threshold for the critical reciprocals.
The unit here is one billionth, as in the integer corner test. -/
namespace Borcea.Small.Angle

def meanCap (m : Nat) : Int := if m = 3 then 475000000 else 470000000

end Borcea.Small.Angle
