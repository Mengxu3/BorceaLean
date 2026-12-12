import Borcea.CentralRadialCode
import Borcea.CentralPlaneBoundCode

namespace Borcea.Central

inductive Rule where
  | zero
  | radial
  | ratio (p : Support)
  | shift (p : Support)

structure Step where
  y : Nat
  e : Rule

namespace Box

def stepOK (d : Box) (X Y : Nat) : Rule → Bool
  | .zero => true
  | .radial => decide (0 < Y ∧ Y ≤ d.a)
  | .ratio p => decide (0 < p.p.Y ∧ p.p.Y ≤ 80 ∧ Y ≤ p.p.Y*100000000 ∧ p.p.Y*100000000 ≤ d.a)
  | .shift _ => true

def step (d : Box) (X Y : Nat) : Rule → Nat
  | .zero => 0
  | .radial => d.q Y*X*X/(S*S)
  | .ratio p => d.ratio p X*X*X/(S*S)
  | .shift p => d.planeBound p (max (p.p.Y*100000000-X) (Y-p.p.Y*100000000))

end Box
end Borcea.Central
