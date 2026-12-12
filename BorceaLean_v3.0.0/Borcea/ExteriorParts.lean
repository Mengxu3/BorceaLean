import Borcea.Weighted
import Borcea.Kernel
import Borcea.Remaining

/-!
# Factors in the integral estimate outside radius two

The weighted resolvent identity bounds the factor multiplying the
terminal integral, with its dependence on the real part of the mean.
At very large degree scales only coarser uniform bounds are needed.
-/
namespace Borcea.Exterior
noncomputable section

open Set Real

variable {m : ℕ} (r : Residual m) {h x : ℝ}

def B (m : ℕ) (h : ℝ) := (1+1/(m:ℝ))*(1-h^2)

private theorem scale_identity (hh : 0 ≤ h) (hh' : h < 1) :
    ((r.a*(1-h^2):ℝ):ℂ)*partsD r.a r.w (1/r.a) h =
    (m:ℂ)*((B m h:ℂ) + ((r.a:ℂ)*primitiveMean r.a r.w-1)) +
      (h:ℂ)*weightedError r.a r.w h := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast r.positive_degree.ne'
  have ha : (r.a:ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
  rw [← weighted_identity r.positive_degree r.closed hh hh']
  unfold partsD B
  push_cast
  field_simp
  ring

theorem prefactor (hh : 0 ≤ h) (hh' : h < 1) :
    ‖partsD r.a r.w (1/r.a) h‖ ≤ ((m:ℝ)/r.a) *
      ((‖(B m h:ℂ) + ((r.a:ℂ)*primitiveMean r.a r.w-1)‖ + h)/(1-h^2)) := by
  have ha := r.pos
  have hs : 0 < 1-h^2 := by nlinarith
  have hb : 0 < r.a*(1-h^2) := mul_pos ha hs
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [← Complex.norm_of_nonneg hb.le,← norm_mul,scale_identity r hh hh',
    Complex.norm_of_nonneg hb.le]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_of_nonneg hh]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((weighted_error_le r.closed hh hh').trans r.sum_norm) hh)).trans_eq ?_
  field_simp

theorem B_nonneg (hh : 0 ≤ h) (hh' : h < 1) : 0 ≤ B m h :=
  mul_nonneg (by positivity) (by nlinarith)

theorem alpha_bounds : 0 ≤ r.a * (primitiveMean r.a r.w).re ∧
    r.a * (primitiveMean r.a r.w).re ≤ 2 := by
  have h := (Complex.abs_re_le_norm _).trans
    (primitive_mean_disk r.positive_degree r.closed r.sum_norm)
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,abs_le] at h
  constructor <;> linarith

private theorem translate_le {z : ℂ} {b : ℝ} (_hb : 0 ≤ b) (hz : ‖z‖ ≤ 1) :
    ‖(b:ℂ)+z‖ ≤ √((b-1)^2+2*b*(z.re+1)) := by
  apply Real.le_sqrt_of_sq_le
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im] at ht ⊢
  linarith

/-- The angle-sensitive version of the terminal factor. -/
theorem prefactor_refined (hh : 0 ≤ h) (hh' : h < 1) :
    ‖partsD r.a r.w (1/r.a) h‖ ≤ ((m:ℝ)/r.a) *
      ((√((B m h-1)^2 + 2*B m h*(r.a*(primitiveMean r.a r.w).re))+h)/(1-h^2)) := by
  have ha := r.pos
  have hs : 0 < 1-h^2 := by nlinarith
  refine (prefactor r hh hh').trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) hs.le) (by positivity))
  have hz := primitive_mean_disk r.positive_degree r.closed r.sum_norm
  rw [norm_sub_rev] at hz
  have ht := translate_le (B_nonneg (m:=m) hh hh') hz
  simpa only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,sub_add_cancel] using ht

theorem D_uniform (hm : 29 ≤ m) (h : ℝ) (hh : h ∈ Icc (0:ℝ) (3/100)) :
    ‖partsD r.a r.w (1/r.a) h‖ ≤ ((m:ℝ)/r.a)*(21/10) := by
  obtain ⟨hl,hu⟩ := hh
  have hh' : h < 1 := by linarith
  have hs : 0 < 1-h^2 := by nlinarith
  have ha := r.pos
  refine (prefactor r hl hh').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ hs]
  have hhB : B m h ≤ 1+1/29 := by
    have hm' : (29:ℝ) ≤ m := by exact_mod_cast hm
    exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1+1/m)
      (show 1-h^2 ≤ 1 from sub_le_self _ (sq_nonneg _))).trans
      (add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) hm'))
  have hz := primitive_mean_disk r.positive_degree r.closed r.sum_norm
  rw [norm_sub_rev] at hz
  have hq := norm_add_le (B m h:ℂ) ((r.a:ℂ)*primitiveMean r.a r.w-1)
  rw [Complex.norm_of_nonneg (B_nonneg hl hh')] at hq
  nlinarith [pow_le_pow_left₀ hl hu 2]

theorem K_uniform (h : ℝ) (hh : h ∈ Icc (0:ℝ) (3/100))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/5)) :
    partsK r.a r.w (1/r.a) h x ≤ ((m:ℝ)/r.a)*(13/10) := by
  obtain ⟨hl,hu⟩ := hh
  obtain ⟨xl,xu⟩ := hx
  have hh' : h < 1 := by linarith
  have hx' : x < 1 := by linarith
  have ha := r.pos
  rw [one_div,div_eq_mul_inv (m:ℝ),mul_comm (m:ℝ)]
  refine (partsK_inv r.positive_degree ha r.closed r.sum_norm xl hx' hl hh').trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have den : 0 < (1-x^2)*(1-h^2) := mul_pos (by nlinarith) (by nlinarith)
  rw [div_le_iff₀ den]
  have hhx := mul_le_mul_of_nonneg_left
    (min_le_left (1:ℝ) (r.a*(primitiveMean r.a r.w).re-1+2*r.a⁻¹)) (add_nonneg xl hl)
  have ht : (1-(1/5)^2)*(1-(3/100)^2) ≤ (1-x^2)*(1-h^2) :=
    mul_le_mul (sub_le_sub_left (pow_le_pow_left₀ xl xu 2) _)
      (sub_le_sub_left (pow_le_pow_left₀ hl hu 2) _) (by norm_num) (by nlinarith)
  linarith only [ht,hhx,xu,hu,mul_le_mul xu hu hl (by norm_num)]

end
end Borcea.Exterior
