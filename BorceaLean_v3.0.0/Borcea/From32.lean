import Borcea.FromThirtyTwo
import Borcea.Pointwise

open Polynomial

namespace Borcea

theorem first_variance_from_32 (p : Polynomial ℂ) (hp : 32 ≤ p.natDegree) :
    criticalHausdorff p ≤ sigmaOne p := by
  refine first_variance_of_degree (m := p.natDegree - 1) (by omega)
    (degree_of_exclusion (by omega) ?_) p (by omega)
  intro r
  have := residual_degree_le_thirty r
  omega

/-- The classification in degrees at least 32, independent of the small degree computations. -/
theorem first_variance_eq_iff_from_32 (p : Polynomial ℂ) (hp : 32 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) :
    rootDistance p.derivative a = sigmaOne p ↔
      (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
      (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) := by
  apply pointwise_sharp_of_exclusion p (by omega) ha
  intro r
  have := residual_degree_le_thirty r
  omega

end Borcea
