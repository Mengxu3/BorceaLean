import Borcea.ExteriorFastCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Borcea.Exterior.Fast

def F.Has (v : F) (x : ℚ) : Prop := 0 < v.q ∧ x = (v.p:ℚ)/v.q

end Borcea.Exterior.Fast
