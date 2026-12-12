import Borcea.FirstVariance
import Borcea.Concentration
import Borcea.EqualityOuter
import Borcea.EqualityNorm
import Borcea.EqualityCubic

/-! # A common reduction for the inequality and all its equality cases

A critical point on the unit circle is allowed throughout. The two
exceptional configurations are dealt with before applying the exclusions.
The contradiction used for the inequality then needs no further estimates.
-/
namespace Borcea
variable {m : ℕ}

theorem labelled_extremal (exclude : Residual m → False)
    (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (hmed : IsGeometricMedian a y c)
    (hd : ∀ z, Critical a y z → totalBudget a y c ≤ ((m:ℝ)+1)*‖z-a‖) :
    (∃ d, ∀ i, y i = d) ∨ ∃ b, CriticalFactorization a y (fun _ => b) := by
  by_cases hl : 3 ≤ m
  · by_contra hn
    obtain ⟨hne,hreg⟩ := not_or.mp hn
    obtain ⟨A,Y,hA,hb,hc,he,hy,hf⟩ := normalize_equality hl a y c hmed hd hne hreg
    have hY : ∃ i, Y i ≠ 0 := not_forall.mp (fun h => hy ⟨0,h⟩)
    obtain ⟨w,hw,hs⟩ := primitive_critical_budget hb
    refine exclude ⟨A,Y,w,hl,hA,hb,hc,he,hf,outer_bound_of_closed hA hb hY he,?_,hw,hs⟩
    intro h₁ h₂
    simpa only [sub_zero,Complex.norm_of_nonneg hA.le] using
      projected_lower_radius h₁ h₂ _ _ _ hb he
  interval_cases m
  · exact Or.inl ⟨y 0,fun i => congrArg y (Subsingleton.elim i 0)⟩
  · exact equality_cubic a y c (by simpa using hd)

theorem degree_of_exclusion (hm : 0 < m) (exclude : Residual m → False) :
    BorceaDegree m := by
  by_contra hf
  obtain ⟨A,Y,_,_,hb,hmed,hd⟩ := (not_borceaDegree_iff_normalized hm).mp hf
  have hclose (z : ℂ) (hz : Critical (A:ℂ) Y z) :
      totalBudget (A:ℂ) Y 0 ≤ ((m:ℝ)+1)*‖z-A‖ := by
    rw [hb]
    exact le_mul_of_one_le_right (by positivity) (hd z hz).le
  apply (normalized_failure_iff hb).mpr hd
  rcases labelled_extremal exclude hm A Y 0 hmed hclose with ⟨d,h⟩|⟨b,h⟩
  · exact borceaAt_coincident_others hm A d Y 0 h
  · exact borceaAt_one_critical_site hm A b Y 0 h

end Borcea
