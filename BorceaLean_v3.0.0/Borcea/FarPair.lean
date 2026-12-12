import Borcea.Centering

/-!
# The interpolation identity and weighted pair estimate in section 4

All pairs below are ordered. The diagonal contributes zero, and each
unordered pair occurs twice. This convention keeps the sums rectangular.
The differentiated product contains only the h interpolated factors.
Any k fixed factors can be reinstated by constant multiplication.
-/

namespace Borcea.Far
open Finset
open scoped ComplexConjugate
noncomputable section

variable {h : ℕ} {x : Fin h → ℂ} {ξ : ℂ}

def variance (x : Fin h → ℂ) (ξ : ℂ) := ∑ i, ‖x i-ξ‖^2

theorem variance_nonneg (x : Fin h → ℂ) (ξ : ℂ) : 0 ≤ variance x ξ := by
  unfold variance
  positivity

theorem variance_eq (hc : ∑ i, x i = (h:ℂ)*ξ) :
    variance x ξ = (∑ i, ‖x i‖^2) - (h:ℝ)*‖ξ‖^2 := by
  have ha := centered_norm_shift12 (fun i => x i-ξ) ξ (mean_centered_sum12 x ξ hc)
  simp only [sub_add_cancel] at ha
  exact eq_sub_of_add_eq ha.symm

theorem variance_bound (hc : ∑ i, x i = (h:ℂ)*ξ) {ω : ℝ} (hs : ∑ i, ‖x i‖ ≤ ω) :
    variance x ξ ≤ ω^2 := by
  rw [variance_eq hc]
  refine (sub_le_self _ (by positivity)).trans ?_
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
    (pow_le_pow_left₀ (by positivity) hs _)

theorem pair_row (hc : ∑ i, x i = (h:ℂ)*ξ) (i : Fin h) :
    (∑ j, ‖x i-x j‖^2) = variance x ξ + (h:ℝ) * ‖x i-ξ‖^2 := by
  have ha := centered_norm_shift12 (fun j => x j-ξ) (ξ-x i) (mean_centered_sum12 x ξ hc)
  simp only [sub_add_sub_cancel, norm_sub_rev ξ (x i)] at ha
  simpa only [norm_sub_rev (x i), variance] using ha

theorem pair_sum (hc : ∑ i, x i = (h:ℂ)*ξ) :
    (∑ i, ∑ j, ‖x i-x j‖^2) = 2*(h:ℝ)*variance x ξ := by
  simp_rw [pair_row hc]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  unfold variance
  ring

theorem weighted_pair_sum (hc : ∑ i, x i = (h:ℂ)*ξ) :
    (∑ i, ∑ j, ‖x i-x j‖^2 * (‖x i‖+‖x j‖)) =
      2*((∑ i, ‖x i‖)*variance x ξ + (h:ℝ)*∑ i, ‖x i‖*‖x i-ξ‖^2) := by
  have he : (∑ i, ∑ j, ‖x i-x j‖^2 * ‖x j‖) =
      ∑ i, ∑ j, ‖x i-x j‖^2 * ‖x i‖ := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [norm_sub_rev]))
  simp only [mul_add, sum_add_distrib]
  rw [he, ← two_mul, ← mul_add]
  congr 1
  simp_rw [← sum_mul, pair_row hc]
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private theorem covariance (hc : ∑ i, x i = (h:ℂ)*ξ) :
    (∑ i, conj (x i)*(x i-ξ)) = (variance x ξ : ℂ) := by
  calc
    _ = ∑ i, (conj (x i-ξ)*(x i-ξ) + conj ξ * (x i-ξ)) := by
      apply sum_congr rfl
      intro i _
      rw [map_sub]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, mean_centered_sum12 x ξ hc, mul_zero, add_zero]
      simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, variance,
        Complex.ofReal_sum, Complex.ofReal_pow]

theorem weighted_variance (hc : ∑ i, x i = (h:ℂ)*ξ) :
    (variance x ξ)^2 ≤ (∑ i, ‖x i‖) * ∑ i, ‖x i‖*‖x i-ξ‖^2 := by
  have hn := norm_sum_le univ (fun i => conj (x i)*(x i-ξ))
  rw [covariance hc, Complex.norm_of_nonneg (variance_nonneg _ _)] at hn
  simp only [norm_mul, Complex.norm_conj] at hn
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt ‖x i‖)
    (fun i => Real.sqrt ‖x i‖*‖x i-ξ‖)
  simp only [← mul_assoc, ← pow_two, mul_pow, Real.sq_sqrt (norm_nonneg _)] at hh
  exact (pow_le_pow_left₀ (variance_nonneg _ _) hn _).trans hh

/-- Lower bound for the weighted mean of the relative sizes of the
omitted pair. This form permits zero variance. -/
theorem weighted_pairs (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 0 < h)
    {Ω : ℝ} (ho : Ω = ∑ i, ‖x i‖) (hp : 0 < Ω) :
    (2*(h:ℝ)*variance x ξ) * (1/(h:ℝ) + variance x ξ/Ω^2) ≤
       ∑ i, ∑ j, ‖x i-x j‖^2 * ((‖x i‖+‖x j‖)/Ω) := by
  simp_rw [← mul_div_assoc, ← sum_div]
  rw [weighted_pair_sum hc, ← ho]
  have hw := weighted_variance hc
  rw [← ho] at hw
  have hh' : 0 < (h:ℝ) := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hw hh'.le]

def factor (x : Fin h → ℂ) (ξ : ℂ) (t θ : ℝ) (i : Fin h) : ℂ :=
  1-(t:ℂ)+(t:ℂ)*(ξ+(θ:ℂ)*(x i-ξ))

def omitted (x : Fin h → ℂ) (ξ : ℂ) (t θ : ℝ) (i j : Fin h) : ℂ :=
  ∏ k ∈ (univ.erase i).erase j, factor x ξ t θ k

private theorem paired (x : Fin h → ℂ) (ξ : ℂ) (t θ : ℝ) (i j : Fin h) :
    (∏ k ∈ univ.erase i, factor x ξ t θ k) * ((t:ℂ)*(x i-x j)) +
    (∏ k ∈ univ.erase j, factor x ξ t θ k) * ((t:ℂ)*(x j-x i)) =
    (-(θ:ℂ)*(t:ℂ)^2)*((x i-x j)^2*omitted x ξ t θ i j) := by
  by_cases he : i = j
  · simp [he]
  rw [← prod_erase_mul (univ.erase i) _ (show j ∈ univ.erase i by simp [Ne.symm he]),
      ← prod_erase_mul (univ.erase j) _ (show i ∈ univ.erase j by simp [he]),
      erase_right_comm (s := univ) (a := j) (b := i)]
  unfold omitted factor
  ring

def pairDerivative (x : Fin h → ℂ) (ξ : ℂ) (t θ : ℝ) : ℂ :=
  (-(θ:ℂ)*(t:ℂ)^2)/(2*(h:ℂ)) * ∑ i, ∑ j, (x i-x j)^2*omitted x ξ t θ i j

/-- Pairwise formula for interpolation, valid even at zeros of a factor. -/
theorem interpolation (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 0 < h) (t θ : ℝ) :
    HasDerivAt (fun r : ℝ => ∏ i, factor x ξ t r i) (pairDerivative x ξ t θ) θ := by
  have hd (i : Fin h) :
      HasDerivAt (fun r : ℝ => factor x ξ t r i) ((t:ℂ)*(x i-ξ)) θ := by
    simpa [factor] using ((((hasDerivAt_id' θ).ofReal_comp.mul_const
      (x i-ξ)).const_add ξ).const_mul (t:ℂ)).const_add (1-(t:ℂ))
  have hp := HasDerivAt.fun_finset_prod (u := univ) (fun i _ => hd i)
  let G (i j : Fin h) := (∏ k ∈ univ.erase i, factor x ξ t θ k) * ((t:ℂ)*(x i-x j))
  have he : (∑ i, ∑ j, (G i j + G j i)) = (2*(h:ℂ)) *
      (∑ i, (∏ k ∈ univ.erase i, factor x ξ t θ k) • ((t:ℂ)*(x i-ξ))) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => G j i), ← two_mul, mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold G
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc, smul_eq_mul]
    ring
  have hm : 2*(h:ℂ) ≠ 0 := by exact_mod_cast (show 2*h ≠ 0 by omega)
  convert hp using 1
  rw [pairDerivative, div_mul_eq_mul_div, div_eq_iff hm, mul_comm _ (2*(h:ℂ)), ← he]
  simp_rw [mul_sum]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => (paired x ξ t θ i j).symm))

end
end Borcea.Far
