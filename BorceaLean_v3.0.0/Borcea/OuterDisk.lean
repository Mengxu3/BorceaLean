import Borcea.Step8B
import Borcea.TwoSites

/-!
# A distant selected zero

This is the first reduction of section 4. A short maximum-modulus
argument replaces the use of Rouché's theorem in the manuscript.
It gives a test in terms of each of the individual radii as well.
-/
open Polynomial Metric
open scoped BigOperators
namespace Borcea
noncomputable section

/-- The one-zero case of Rouché, with a nonzero leading coefficient.
If the indicated zero were absent, exp(z / (F(z) - k z)) would have
modulus one at zero and strictly smaller modulus on the unit circle. -/
theorem disk_zero_of_boundary {F : ℂ → ℂ} {k : ℝ}
    (hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ F z)
    (hb : ∀ z, ‖z‖ = 1 → ‖F z‖ < k) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ F z = (k : ℂ) * z := by
  by_contra! hn
  let H : ℂ → ℂ := fun z => Complex.exp (z / (F z - (k : ℂ) * z))
  have hH : DiffContOnCl ℂ H (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    have hd' : DifferentiableAt ℂ (fun w : ℂ => F w - (k : ℂ)*w) z :=
      (hd z hz').sub ((differentiableAt_fun_id (𝕜 := ℂ) (x := z)).const_mul (k : ℂ))
    exact ((differentiableAt_fun_id.div hd' (sub_ne_zero.mpr (hn z hz'))).cexp).differentiableWithinAt
  have ho : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      isBounded_ball ⟨0, ho⟩ hH
  rw [frontier_ball _ one_ne_zero] at hz
  have hz1 : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hz0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero : ‖z‖ ≠ 0)
  have hneg : (F z / z - (k : ℂ)).re < 0 := by
    have h := Complex.re_le_norm (F z / z)
    rw [Complex.sub_re, Complex.ofReal_re]
    rw [norm_div, hz1, div_one] at h
    exact sub_neg.mpr (h.trans_lt (hb z hz1))
  have hh : 0 < Complex.normSq (F z / z - (k : ℂ)) := by
    rw [Complex.normSq_pos]
    intro he
    rw [he, Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  have he : z / (F z - (k : ℂ)*z) = (F z / z - (k : ℂ))⁻¹ := by
    rw [div_sub' hz0, inv_div, mul_comm z (k : ℂ)]
  have h1 : ‖H z‖ < 1 := by
    dsimp [H]
    rw [Complex.norm_exp, Real.exp_lt_one_iff, he, Complex.inv_re]
    exact div_neg_of_neg_of_pos hneg hh
  have hm : ‖H 0‖ ≤ ‖H z‖ := hmax (subset_closure ho)
  have he0 : ‖H 0‖ = 1 := by simp [H]
  exact lt_irrefl _ ((he0.symm.le.trans hm).trans_lt h1)

/-- A zero of the partial fraction expression yields an actual
derivative zero. No simplicity assumptions about the other roots. -/
theorem critical_from_disk_zero {m : ℕ} (a w : ℂ) (y : Fin m → ℂ)
    (h : ∀ i, a-w-y i ≠ 0) (haw : a-w ≠ 0)
    (he : a - w*(∑ i, y i / (a-w-y i)) = (((m:ℝ)+1:ℝ):ℂ) * w) :
    Critical a y (a-w) := by
  classical
  have hs : (a-w)*(∑ i, (a-w-y i)⁻¹) = (m:ℂ) + ∑ i, y i / (a-w-y i) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, ((1:ℂ) + y i / (a-w-y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [h i]
        ring
      _ = _ := by simp [Finset.sum_add_distrib]
  have hid : 1 - w*(∑ i, (a-w-y i)⁻¹) = 0 := by
    apply mul_left_cancel₀ haw
    push_cast at he
    linear_combination he - w * hs
  have hp : (derivative (∏ i, (X-C (y i)))).eval (a-w) =
      (∑ i, (a-w-y i)⁻¹)*(∏ i, (a-w-y i)) := by
    rw [derivative_finset_linear8B Finset.univ y]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hp' : (∏ j ∈ Finset.univ.erase i, (a-w-y j))*(a-w-y i) = ∏ j, (a-w-y j) :=
      Finset.prod_erase_mul _ _ hi
    rw [← hp']
    field_simp [h i]
  unfold Critical targetPolynomial
  rw [Polynomial.derivative_mul]
  simp only [Polynomial.derivative_X_sub_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_mul]
  rw [hp]
  linear_combination (∏ i, (a-w-y i)) * hid

/-- Separate-radius sufficient criterion for a critical point in the unit disk about a. -/
theorem outer_individual {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (ha : 1 < ‖a‖) (hsep : ∀ i, 1 + ‖y i‖ < ‖a‖)
    (h : ‖a‖ + ∑ i, ‖y i‖ / (‖a‖ - 1 - ‖y i‖) < (m:ℝ)+1) :
    ∃ z, Critical a y z ∧ ‖z - a‖ ≤ 1 := by
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) :
      ‖a‖ - 1 - ‖y i‖ ≤ ‖a - w - y i‖ := by
    linarith [norm_sub_norm_le a w, norm_sub_norm_le (a-w) (y i)]
  have hne (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : a - w - y i ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [hsep i]) (hl w hw i))
  let S (w : ℂ) := ∑ i, y i / (a-w-y i)
  let F (w : ℂ) := a - w * S w
  have hd (w : ℂ) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ F w := by
    have ds : DifferentiableAt ℂ S w := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact (differentiableAt_const _).div
        (((differentiableAt_const _).sub (differentiableAt_fun_id)).sub_const (y i)) (hne w hw i)
    exact (differentiableAt_const _).sub ((differentiableAt_fun_id).mul ds)
  have hb (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ < (m:ℝ)+1 := by
    apply lt_of_le_of_lt (norm_sub_le a (w*S w))
    rw [norm_mul, hw, one_mul]
    refine lt_of_le_of_lt (add_le_add_left ?_ _) h
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith [hsep i]) (hl w hw.le i)
  obtain ⟨w, hw, he⟩ := disk_zero_of_boundary hd hb
  have hn : a-w ≠ 0 := sub_ne_zero.mpr (by intro h'; rw [h'] at ha; exact not_lt_of_ge hw ha)
  refine ⟨a-w, critical_from_disk_zero a w y (hne w hw) hn he, ?_⟩
  simpa using hw

/-- The exterior range of section 4, including the collapsed endpoint. -/
theorem borcea_outer {m : ℕ} (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ)
    (hb : totalBudget a y 0 = (m:ℝ)+1) (ha : (m:ℝ)+3 < 2*‖a‖) : BorceaAt a y 0 := by
  have hsum : ‖a‖ + ∑ i, ‖y i‖ = (m:ℝ)+1 := by simpa [totalBudget,otherBudget] using hb
  have h0 : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hi (i : Fin m) : ‖y i‖ ≤ ∑ j, ‖y j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)
  rcases h0.eq_or_lt with hzero | hpos
  · apply borceaAt_two_sites hm a 0 y 0
    intro i
    right
    exact norm_eq_zero.mp (le_antisymm ((hi i).trans hzero.symm.le) (norm_nonneg _))
  let d := ‖a‖ - 1 - ∑ i, ‖y i‖
  have hd : 1 < d := by dsimp [d]; linarith
  have hd' (i : Fin m) : d ≤ ‖a‖ - 1 - ‖y i‖ := by dsimp [d]; linarith [hi i]
  have hu : ‖a‖ + ∑ i, ‖y i‖ / (‖a‖-1-‖y i‖) < (m:ℝ)+1 := by
    rw [← hsum]
    apply add_lt_add_left
    calc
      _ ≤ ∑ i, ‖y i‖ / d :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (hd' i)
      _ < _ := by
        rw [← Finset.sum_div]
        exact div_lt_self hpos hd
  obtain ⟨z, hz, hz'⟩ := outer_individual a y (by linarith) (by intro i; linarith [hd' i]) hu
  exact ⟨z,hz,by rw [hb]; simpa using mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (m:ℝ)+1)⟩
end
end Borcea
