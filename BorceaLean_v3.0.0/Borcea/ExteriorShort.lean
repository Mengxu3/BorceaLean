import Borcea.ExteriorShortLog
import Borcea.ExteriorLogScalar

/-!
# Logarithmic correction for the exterior ray

The small endpoint range has nonnegative angular correction.
Between one half and one the correction is bounded below by -y/3.
-/
namespace Borcea.Exterior
noncomputable section
variable {t y : ℝ}

private theorem normalize_short (ht : 0 < t) (hy : 0 ≤ y) (hp : t*y < 1) :
    0 ≤ k t y ∧ 0 ≤ u t y ∧
    u t y = y*(1-t*y)/(1+y)^2 ∧
    v t y * (1+t) = t*(Real.log (1+k t y*(1+t))-k t y*(1+t)/(1+k t y*(1+t))) := by
  have hd := sub_pos.mpr hp
  have hk : 0 ≤ k t y := div_nonneg hy hd.le
  have he : 1+k t y*(1+t) = (1+y)/(1-t*y) := by
    unfold k
    rw [div_mul_eq_mul_div,eq_div_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  refine ⟨hk,by unfold u; positivity,?_,?_⟩
  · rw [u,he,k]
    field_simp
  · unfold v b
    have hv : 0 < 1+k t y*(1+t) := by positivity
    field_simp

theorem short_correction (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    v t y ≤ 2*u t y ∧ 0 ≤ min (2*b t y - k t y) (u t y - v t y) := by
  have hp : t*y < 1 := by nlinarith [mul_le_mul ht' hy' hy (by norm_num)]
  obtain ⟨hk,hu,_,hv⟩ := normalize_short ht hy hp
  have hx : k t y*(1+t) ≤ 1 := by
    rw [k,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hp)]
    linarith [mul_le_mul ht' hy' hy (by norm_num)]
  obtain ⟨hl,hr⟩ := short_log (mul_nonneg hk (by positivity)) hx ht.le ht'
  have h1 : v t y ≤ u t y := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1+t by positivity)).mp
    rw [hv,u,div_mul_eq_mul_div]
    exact hr
  refine ⟨by linarith,le_min ?_ (sub_nonneg.mpr h1)⟩
  rw [sub_nonneg,b,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+t)]
  exact hl

theorem long_correction (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    v t y ≤ 2*u t y ∧ -y/3 ≤ min (2*b t y - k t y) (u t y - v t y) := by
  have hy0 : 0 ≤ y := by linarith
  have hp : t*y < 1 := by linarith [mul_le_of_le_one_right ht.le hy']
  obtain ⟨hk,hu,he,hv⟩ := normalize_short ht hy0 hp
  have hx : k t y*(1+t) ≤ 3 := by
    rw [k,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hp)]
    linarith [mul_le_of_le_one_right ht.le hy']
  obtain ⟨hl,hr⟩ := long_log (mul_nonneg hk (by positivity)) hx ht.le ht'
  have h1 : v t y ≤ 7/4*u t y := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1+t by positivity)).mp
    rw [hv,u,mul_assoc,div_mul_eq_mul_div (k t y)]
    exact hr
  have h2 : 46/100*k t y ≤ b t y := by
    rw [b,le_div_iff₀ (show 0 < 1+t by positivity)]
    linarith only [hl]
  have h3 : k t y ≤ 2*y := by
    rw [k,div_le_iff₀ (sub_pos.mpr hp)]
    linarith only [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right ht.le hy').trans ht') hy0]
  have h4 : u t y ≤ 4/9*y := by
    rw [he,div_le_iff₀ (by positivity : 0 < (1+y)^2)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1/2) (add_le_add le_rfl hy) 2
    linarith only [mul_le_mul_of_nonneg_left hh hy0,mul_nonneg ht.le (sq_nonneg y)]
  exact ⟨by linarith,le_min (by linarith) (by linarith)⟩

end
end Borcea.Exterior
