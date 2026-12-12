import Borcea.EqualityReduction
import Borcea.EqualityTransfer
import Borcea.EqualityConverse

/-! The classification applies to the specified zero. -/
open Polynomial
namespace Borcea

theorem pointwise_sharp_of_exclusion
    (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) {a : ℂ} (ha : p.eval a = 0)
    (exclude : Residual (p.natDegree - 1) → False) :
    rootDistance p.derivative a = sigmaOne p ↔
      (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
      (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) := by
  refine ⟨exceptional_of_pointwise_equality p a hp ha ?_, pointwise_equality_of_exceptional p a hp ha⟩
  intro m hn
  exact labelled_extremal (m := m) (by simpa [← hn] using exclude)

end Borcea
