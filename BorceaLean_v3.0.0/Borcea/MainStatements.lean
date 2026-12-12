import Borcea.MainDefinitions

/-! # Borcea's first variance inequality and pointwise equality
This module contains propositions only. Their proofs are in Borcea.Proofs. -/

open Polynomial
namespace Borcea

/-- Theorem A. Every root is within the first variance of a critical point. -/
def FirstVariance : Prop :=
  ∀ p : Polynomial ℂ, 2 ≤ p.natDegree → criticalHausdorff p ≤ sigmaOne p

/-- The same conclusion at a specified root. A single critical point works
for every choice of centre. This version uses only Mathlib notation. -/
def FirstVarianceExplicit : Prop :=
  ∀ (p : Polynomial ℂ), 2 ≤ p.natDegree → ∀ a : ℂ, p.eval a = 0 →
    ∃ w : ℂ, p.derivative.eval w = 0 ∧
      ∀ c : ℂ, ‖w - a‖ ≤ (p.roots.map (fun z => ‖z - c‖)).sum / (p.natDegree : ℝ)

/-- Theorem B. Equality at the chosen root. Both alternatives include pure
powers. For positive variance they describe a regular polygon or a simple
selected root with every other root at a single different site. -/
def EqualityAtRoot : Prop :=
  ∀ (p : Polynomial ℂ), 2 ≤ p.natDegree → ∀ a : ℂ, p.eval a = 0 →
    (rootDistance p.derivative a = sigmaOne p ↔
      (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
      (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))))

end Borcea
