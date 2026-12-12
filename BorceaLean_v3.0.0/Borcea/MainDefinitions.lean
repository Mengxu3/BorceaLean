import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-! # Distances for a complex polynomial

Only Mathlib is imported. The public statements assume degree at least two.
Repeated roots count separately in the sum, but once in the set of sites. -/
open Polynomial
namespace Borcea
noncomputable section

/-- Sum of distances to a centre, counting roots with algebraic multiplicity. -/
def rootBudget (p : Polynomial ℂ) (c : ℂ) : ℝ :=
  (p.roots.map (fun z => ‖z - c‖)).sum

/-- Mean distance to a centre, divided by the actual polynomial degree. -/
def rootMean (p : Polynomial ℂ) (c : ℂ) : ℝ :=
  rootBudget p c / (p.natDegree : ℝ)

/-- First variance (for positive degree). -/
def sigmaOne (p : Polynomial ℂ) : ℝ :=
  sInf (Set.range (rootMean p))

/-- The underlying set of roots. Multiplicities do not affect distances. -/
def rootSet (p : Polynomial ℂ) : Set ℂ :=
  {z | z ∈ p.roots}

/-- Distance from a point to the root set of a nonconstant polynomial. -/
def rootDistance (q : Polynomial ℂ) (a : ℂ) : ℝ :=
  sInf ((fun w : ℂ => ‖w - a‖) '' rootSet q)

/-- One-sided Hausdorff distance from the roots of p to the roots of q.
    The intended domain is pairs of nonconstant complex polynomials. -/
def directedHausdorff (p q : Polynomial ℂ) : ℝ :=
  sSup ((rootDistance q) '' rootSet p)

/-- The distance between a polynomial's roots and its critical points. -/
def criticalHausdorff (p : Polynomial ℂ) : ℝ :=
  directedHausdorff p p.derivative

end
end Borcea
