import Borcea.CentralStepsCode
import Borcea.CentralExpCode

/-! Integer rectangles for the terminal portion of the central integral.
The last rectangle may extend past the exact endpoint. -/
namespace Borcea.Central.Box

def tailOK (d : Box) (c z : Nat) : List Step → Bool
  | [] => decide (d.b - z ≤ c)
  | ⟨Y, e⟩ :: steps =>
    decide (c ≤ Y) && d.stepOK c Y e && d.tailOK Y z steps

def tailCost (d : Box) (c : Nat) : List Step → Nat
  | [] => 0
  | ⟨Y, e⟩ :: steps =>
    (Y-c)*rateUp d.M d.N (d.step c Y e)/S + 1 + d.tailCost Y steps

end Borcea.Central.Box
