
import Borcea.Core

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- The derivative evaluated at the distinguished root. -/
theorem derivative_at_target {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).derivative.eval a =
      ∏ i : Fin m, (a - y i) := by
  simp [targetPolynomial, Polynomial.derivative_mul,
    Polynomial.derivative_sub]
  simp [Polynomial.eval_prod]

/-- A repeated target root is itself a critical point. -/
theorem repeated_target_critical {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ)
    (i : Fin m) (hi : y i = a) :
    Critical a y a := by
  unfold Critical
  rw [derivative_at_target]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]

/-- Borcea's inequality holds at every repeated root. -/
theorem repeated_target_borcea {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (i : Fin m) (hi : y i = a) :
    BorceaAt a y c := by
  refine ⟨a, repeated_target_critical a y i hi, ?_⟩
  simp [totalBudget, otherBudget] <;> positivity

/-- Exact characterization of a Gershgorin counterexample. -/
theorem not_gershgorinAt_iff {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) :
    ¬ GershgorinAt a y c ↔
      ∀ w : ℂ, Critical a y w →
        otherBudget y c <
          ‖((m : ℂ) + 1) * w - (m : ℂ) * a - c‖ := by
  constructor
  · intro h w hw
    exact lt_of_not_ge (fun hle => h ⟨w, hw, hle⟩)
  · rintro h ⟨w, hw, hbound⟩
    exact (not_lt_of_ge hbound) (h w hw)

end
end Borcea

#print axioms Borcea.derivative_at_target
#print axioms Borcea.repeated_target_critical
#print axioms Borcea.repeated_target_borcea
#print axioms Borcea.not_gershgorinAt_iff
