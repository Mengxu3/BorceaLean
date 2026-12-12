import Borcea.QuarticKernel
import Borcea.SmallSignedDegrees
import Borcea.Seven
import Borcea.Pointwise

/-! A standalone small-degree theorem. Its proof uses none of the
subdivision trees for degree eight or higher. -/
open Polynomial
namespace Borcea

theorem Residual.exclude_through_seven {m : ℕ} (hu : m ≤ 6) (r : Residual m) : False := by
  have hl := r.degree
  by_cases h : m = 3
  · subst m
    exact Small.Quartic.exclude r
  by_cases h : m ≤ 5
  · exact degree_five_through_six (by omega) h r
  have : m = 6 := by omega
  subst m
  exact Seven.impossible r

theorem first_variance_through_seven (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    (hu : p.natDegree ≤ 7) : criticalHausdorff p ≤ sigmaOne p :=
  first_variance_of_degree (m := p.natDegree - 1) (by omega)
    (degree_of_exclusion (by omega) (Residual.exclude_through_seven (by omega))) p (by omega)

end Borcea
