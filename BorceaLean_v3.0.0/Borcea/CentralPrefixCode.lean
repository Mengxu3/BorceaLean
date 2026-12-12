import Borcea.CentralStepsCode
import Borcea.CentralKernelCode
import Borcea.CentralExpCode

/-! Integer trapezoids with arbitrary step width for the initial
interval of integration in a finite degree box. -/
namespace Borcea.Central.Box

def trap (X Y h K E : Nat) : Nat :=
  (Y-X)*((X-h+(h-X))+(Y-h+(h-Y)))*K*E/(2*S^3)+1

def prefixStepsOK (d : Box) (c X : Nat) : List Step → Bool
  | [] => X == c
  | ⟨Y, e⟩ :: xs =>
    decide (X ≤ Y ∧ Y ≤ c) && d.stepOK X Y e && d.prefixStepsOK c Y xs

def prefixStepsCost (d : Box) (h X : Nat) : List Step → Nat
  | [] => 0
  | ⟨Y, e⟩ :: xs =>
    trap X Y h (d.K h Y) (rateUp d.M d.N (d.step X Y e)) + d.prefixStepsCost h Y xs

def prefixOK (d : Box) (c : Nat) (endRule : Rule) (steps : List Step) : Bool :=
  d.stepOK c c endRule && d.prefixStepsOK c 0 steps

def boundary (d : Box) (c g : Nat) : Nat :=
  (S*S-d.tlo*c)*expUp 0 (d.M*g)/(S*S)+1

def prefixCost (d : Box) (c h : Nat) (endRule : Rule) (steps : List Step) : Nat :=
  d.boundary c (d.step c c endRule) + d.prefixStepsCost h 0 steps

end Borcea.Central.Box
