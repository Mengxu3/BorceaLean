import Borcea.FarOriginGamma
import Borcea.FarSplitError

/-!
# The integrated interpolation error in the uniform range of §4

The powers of m cancel from each summand, leaving the same finite
sum for every degree in the range.
-/

open Real MeasureTheory Finset
namespace Borcea.Far
noncomputable section
variable {m k h : ℕ} {u V W : ℝ}

private theorem sum_nonneg_bound (hk : k ≤ 8) (hu : u ≤ 1) : 0 ≤ errorSum k u := by
  have hp := H_pos hk hu
  have hv : 0 ≤ 1-u := sub_nonneg.mpr hu
  exact Finset.sum_nonneg fun j _ => by positivity

private theorem error_moment (hm : 80 ≤ m) (hk : k ≤ 8)
    (hu : u ≤ 1) (hw : 0 ≤ W) (hw' : W ≤ (m:ℝ)*(1-u)/max (k:ℝ) 1) :
    (∫ t in (0:ℝ)..1, t^2*(1+W*t)^k*exp (-(m:ℝ)*H k u*t)) ≤
      2/(m:ℝ)^3*errorSum k u := by
  have hp := H_pos hk hu
  have hr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [neg_mul]
  refine (exp_product_bound k hw (mul_pos hr hp)).trans ?_
  rw [errorSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw hw' j) (Nat.cast_nonneg (k.choose j))) (by positivity)).trans ?_
  rw [mul_div_assoc, mul_pow (m:ℝ) ((1-u)/max (k:ℝ) 1), mul_pow (m:ℝ) (H k u),
    pow_add (m:ℝ)]
  apply le_of_eq
  field_simp

/-- The error after multiplication by the outer normalization factor. -/
theorem error_integral_bound (hm : 80 ≤ m) (hk : k ≤ 8) (hh : h ≤ m)
    (_hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ V) (hv' : V ≤ ((m:ℝ)*u/4)^2)
    (hw : 0 ≤ W) (hw' : W ≤ (m:ℝ)*(1-u)/max (k:ℝ) 1) :
    ((h:ℝ)+1)*(5/4)/((m:ℝ)+1) * (((m:ℝ)+1)*V/2 *
      ∫ t in (0:ℝ)..1, t^2*(1+W*t)^k*exp (-(m:ℝ)*H k u*t)) ≤
      81/80*(5/4)*(u/4)^2*errorSum k u := by
  have hp := sum_nonneg_bound hk hu'
  have hr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : ((h:ℝ)+1)/(m:ℝ) ≤ 81/80 := by
    rw [div_le_iff₀ hr]
    linarith [show (80:ℝ) ≤ m by exact_mod_cast hm, show (h:ℝ) ≤ m by exact_mod_cast hh]
  have he := error_moment hm hk hu' hw hw'
  have h₁ : ((m:ℝ)+1)*V/2 ≤ ((m:ℝ)+1)*((m:ℝ)*u/4)^2/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by positivity)) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ((m:ℝ)+1)*V/2)) (mul_le_mul_of_nonneg_right h₁ (by positivity)))
      (show 0 ≤ ((h:ℝ)+1)*(5/4)/((m:ℝ)+1) by positivity)).trans ?_
  calc
    _ = ((h:ℝ)+1)/(m:ℝ)*(5/4)*(u/4)^2*errorSum k u := by field_simp
    _ ≤ _ := by gcongr

end
end Borcea.Far
