import Borcea.Remaining

/-!
# A lower bound for the mean squared reciprocal radius

For any t at most one with ta at most one, the positive part of
t minus a reciprocal radius is bounded by both the radius deficit
and the corresponding critical radius. Squaring and summing permits
a single application of Cauchy–Schwarz.
-/
namespace Borcea.Residual
noncomputable section
open Finset
variable {m : ℕ} (r : Residual m)

private theorem radial_gap {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hta : t*r.a ≤ 1)
    (i : Fin m) :
    (max 0 (t-‖reciprocal8 r.a r.w i‖))^2 ≤
      ‖r.w i‖-1+r.a*(reciprocal8 r.a r.w i).re := by
  let q := reciprocal8 r.a r.w i
  have hq : ‖q‖ ≤ 1 := primitive_reciprocal_le r.closed i
  have he : ‖1-(r.a:ℂ)*q‖ = ‖r.w i‖*‖q‖ := primitive_far_factor r.closed i
  have htq := norm_sub_norm_le (1:ℂ) ((r.a:ℂ)*q)
  rw [norm_one,norm_mul,Complex.norm_of_nonneg r.pos.le,he] at htq
  have h₁ : max 0 (t-‖q‖) ≤ 1-‖q‖ :=
    max_le (sub_nonneg.mpr hq) (sub_le_sub_right ht' _)
  have h₂ : max 0 (t-‖q‖) ≤ ‖r.w i‖ := by
    apply max_le (norm_nonneg _)
    calc
      t-‖q‖ ≤ t*(1-r.a*‖q‖) := by
        linarith only [mul_le_mul_of_nonneg_right hta (norm_nonneg q)]
      _ ≤ t*(‖r.w i‖*‖q‖) := mul_le_mul_of_nonneg_left htq ht
      _ ≤ ‖r.w i‖ := (mul_le_of_le_one_left (by positivity) ht').trans
        (mul_le_of_le_one_right (norm_nonneg _) hq)
  have h₃ := Complex.re_le_norm (1-(r.a:ℂ)*q)
  rw [he,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h₃
  change (max 0 (t-‖q‖))^2 ≤ ‖r.w i‖-1+r.a*q.re
  rw [sq]
  exact (mul_le_mul h₂ h₁ (le_max_left _ _) (norm_nonneg _)).trans (by linarith only [h₃])

theorem radial_lower_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hta : t*r.a ≤ 1) :
    t^2 - 2*Real.sqrt (r.a*(primitiveMean r.a r.w).re) ≤
      (∑ i, ‖reciprocal8 r.a r.w i‖^2)/(m:ℝ) := by
  let u (i : Fin m) := max 0 (t-‖reciprocal8 r.a r.w i‖)
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  have he : (∑ i, (reciprocal8 r.a r.w i).re) = (m:ℝ)*(primitiveMean r.a r.w).re := by
    have he' : ∑ i, reciprocal8 r.a r.w i = (m:ℂ)*primitiveMean r.a r.w := by
      rw [primitiveMean,mul_div_cancel₀ _ hm']
    rw [← Complex.re_sum,he',Complex.mul_re]
    simp
  have hs : (∑ i, (u i)^2) ≤ (m:ℝ)*(r.a*(primitiveMean r.a r.w).re) := by
    have hh := sum_le_sum (s:=univ) fun i _ => r.radial_gap ht ht' hta i
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,he] at hh
    unfold u
    linarith only [hh,r.sum_norm]
  have hcs : (∑ i, u i)^2 ≤ (m:ℝ)*∑ i, (u i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) u
  have hsum : (∑ i, u i) ≤ (m:ℝ)*Real.sqrt (r.a*(primitiveMean r.a r.w).re) := by
    apply le_of_sq_le_sq _ (by positivity)
    have ha : 0 ≤ r.a*(primitiveMean r.a r.w).re :=
      nonneg_of_mul_nonneg_right ((sum_nonneg fun i _ => sq_nonneg (u i)).trans hs) hm
    rw [mul_pow,Real.sq_sqrt ha]
    linarith only [hcs,mul_le_mul_of_nonneg_left hs hm.le]
  have hi (i : Fin m) : t^2 - 2*u i ≤ ‖reciprocal8 r.a r.w i‖^2 := by
    have hp : 0 ≤ u i := le_max_left _ _
    have hq := primitive_reciprocal_le r.closed i
    have hh := mul_le_mul_of_nonneg_left (show t-‖reciprocal8 r.a r.w i‖ ≤ u i from
      le_max_right _ _) (add_nonneg ht (norm_nonneg (reciprocal8 r.a r.w i)))
    linarith only [hh,mul_le_mul_of_nonneg_right (add_le_add ht' hq) hp]
  have hh := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hh
  rw [le_div_iff₀ hm]
  linarith only [hh,hsum]

end
end Borcea.Residual
