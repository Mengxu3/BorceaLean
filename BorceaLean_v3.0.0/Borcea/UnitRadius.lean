import Borcea.IntegralPolarization
import Borcea.Polar
import Borcea.Diagonal
import Borcea.SmallBounds

/-!
# Upper radius for degrees four through six

The integral is polarized one argument at a time. Only the diagonal
nonvanishing lemma depends on the restriction to these three degrees.
-/

open Polynomial MeasureTheory
namespace Borcea.Small
noncomputable section

/-- A disk coincidence principle for weighted integrals of products. -/
theorem polarized_integral_ne {k : ℕ} {A : ℝ → ℂ} (hA : Continuous A)
    {f : Polynomial ℂ} (hd : f.natDegree ≤ k) (he : ∀ z, f.eval z = J A k z)
    (hf : ∀ z, ‖z‖ < 1 → f.eval z ≠ 0) (q : Fin k → ℂ) (hq : ∀ j, ‖q j‖ < 1) :
    (∫ t in (0:ℝ)..1, A t * ∏ j, (1-q j*(t:ℂ))) ≠ 0 := by
  induction k generalizing A f with
  | zero =>
    have h := hf 0 (by simp)
    rw [he] at h
    simpa [J] using h
  | succ k ih =>
    let u := q 0
    let g := C (((k+1:ℕ):ℂ))*f + (C u-X)*f.derivative
    let B := fun t : ℝ => ((k:ℂ)+1)*A t*(1-u*(t:ℂ))
    have hb : Continuous B := by unfold B; fun_prop
    have hd' : g.natDegree ≤ k := polar_degree (Nat.succ_pos k) hd u
    have he' (z : ℂ) : g.eval z = J B k z := by
      simpa [g, B] using J_polar hA k u he z
    have hf' (z : ℂ) (hz : ‖z‖ < 1) : g.eval z ≠ 0 := by
      simpa [g] using polar_step (Nat.succ_pos k) hd hf u (hq 0) z hz
    have h := ih hb hd' he' hf' (fun j => q j.succ) (fun j => hq j.succ)
    have hh : (∫ t in (0:ℝ)..1, B t * ∏ j : Fin k, (1-q j.succ*(t:ℂ))) =
        ((k:ℂ)+1)*(∫ t in (0:ℝ)..1, A t * ∏ j, (1-q j*(t:ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [B, u]
      rw [Fin.prod_univ_succ]
      ring
    rw [hh] at h
    exact right_ne_zero_of_mul h

theorem diag_integral (m : ℕ) (z : ℂ) :
    (diag m).eval z = J (fun _ => (m:ℂ)+1) m z := by
  by_cases h : z = 0
  · subst z
    simp [diag_eval_sum, J]
  · exact mul_left_cancel₀ h ((diag_eval m z).trans (J_constant m z).symm)

theorem diag_degree (m : ℕ) : (diag m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  rw [natDegree_pow]
  have h : (1-X : Polynomial ℂ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left k h).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- A critical point in the closed unit disk whenever 0 and 1 are roots.
No assumption about the locations of the remaining roots is needed. -/
theorem unit_critical {m : ℕ} (hl : 3 ≤ m) (hu : m ≤ 5)
    (y : Fin m → ℂ) (hy : ∃ i, y i = 1) :
    ∃ z : ℂ, Critical 0 y z ∧ ‖z‖ ≤ 1 := by
  obtain ⟨w,hf⟩ := exists_critical_factorization 0 y
  by_contra! h
  have hw (j : Fin m) : 1 < ‖w j‖ := h _ (critical_of_factorization _ _ _ hf j)
  have hq (j : Fin m) : ‖(w j)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hw j)
  have hn := polarized_integral_ne continuous_const (diag_degree m) (diag_integral m)
    (diag_ne hl hu) (fun j => (w j)⁻¹) hq
  rw [intervalIntegral.integral_const_mul, integral_vanish y w hf hw hy, mul_zero] at hn
  exact hn rfl

end
end Borcea.Small
