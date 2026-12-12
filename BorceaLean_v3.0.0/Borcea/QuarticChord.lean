import Borcea.QuarticDirections

/-! The sum of the two distances in any pairing of the four roots
is no larger than the total budget. Using the outer pair gives both
the aperture restriction and the main quadratic inequality. -/
namespace Borcea.Small.Quartic
open scoped ComplexConjugate

private theorem pair_scalar {u v w c D : ℝ} (hu : 0 < u) (hv : 1/4 ≤ v) (hw : 0 < w)
    (hd : 0 ≤ D) (he : D^2 = (u-w)^2+2*u*w*(1-c))
    (hc : D/(u*w)+v⁻¹ ≤ 4) (hp : 4*u*v*w ≤ 1) :
    -(1/2) < c ∧
    2*u*w*v^2*(1-c) ≤ (4*v-1)^2*u^2*w^2-v^2*(u-w)^2 := by
  have hv' : 0 < v := by linarith
  have hm : v*D ≤ (4*v-1)*u*w := by
    field_simp at hc
    linarith only [hc]
  have hm' := pow_le_pow_left₀ (mul_nonneg hv'.le hd) hm 2
  have h : 2*u*w*v^2*(1-c) ≤ (4*v-1)^2*u^2*w^2-v^2*(u-w)^2 := by
    linarith only [hm',congrArg (fun x => v^2*x) he]
  refine ⟨?_,h⟩
  have hs : 2*v^2*(1-c) ≤ (4*v-1)^2*u*w := by
    apply le_of_mul_le_mul_left _ (mul_pos hu hw)
    linarith only [h,mul_nonneg (sq_nonneg v) (sq_nonneg (u-w))]
  have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*v by positivity)
  have ht := mul_le_mul_of_nonneg_left hp (sq_nonneg (4*v-1))
  have ho := mul_nonneg (sq_nonneg (4*v-3)) (show 0 ≤ 16*v-3 by linarith)
  apply lt_of_mul_lt_mul_left _ (pow_pos hv' 3).le
  linarith only [hf,ht,ho,pow_pos hv' 3]

theorem pair {x y z : ℂ} (hx : 0 < ‖x‖) (hy : 1/4 ≤ ‖y‖) (hz : 0 < ‖z‖)
    (hc : ‖x⁻¹-z⁻¹‖+‖y⁻¹‖ ≤ 4) (hp : 4*‖x‖*‖y‖*‖z‖ ≤ 1) :
    -(1/2) < dot (dir x) (dir z) ∧
    2*‖x‖*‖z‖*‖y‖^2*(1-dot (dir x) (dir z)) ≤
      (4*‖y‖-1)^2*‖x‖^2*‖z‖^2-‖y‖^2*(‖x‖-‖z‖)^2 := by
  have he : ‖x-z‖^2 = (‖x‖-‖z‖)^2+2*‖x‖*‖z‖*(1-dot (dir x) (dir z)) := by
    have h : (x*conj z).re = ‖x‖*‖z‖*dot (dir x) (dir z) := by
      rw [show x*conj z = ((‖x‖:ℂ)*dir x)*conj ((‖z‖:ℂ)*dir z) by rw [dir_mul hx,dir_mul hz],
        map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
      rfl
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,h]
    ring
  have hn : x⁻¹-z⁻¹ = (z-x)/(x*z) := by
    have hxn := norm_pos_iff.mp hx
    have hzn := norm_pos_iff.mp hz
    field_simp
  rw [hn,norm_div,norm_mul,norm_sub_rev z x,norm_inv] at hc
  exact pair_scalar hx hy hz (norm_nonneg _) he hc hp

end Borcea.Small.Quartic
