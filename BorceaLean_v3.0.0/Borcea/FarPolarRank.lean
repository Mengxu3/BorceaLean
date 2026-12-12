import Borcea.FarPolarCoeff
import Borcea.FarComparison

/-! An exact integer certificate for the disk witness in the finite search. -/
namespace Borcea.Far.Rank
noncomputable section

private theorem cancel_scale {D N : ℕ} (hD : 0 < D) (hN : 0 < N)
    (L S : ℕ) (x y : ℝ)
    (h : (128:ℝ)*L*D ≤ 128*N*((D:ℝ)*x) - S*N*((D:ℝ)*y)) :
    (L:ℝ)/N ≤ x - (S:ℝ)/128*y := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (128:ℝ)*D)
  linarith only [h]

theorem verify_sound {d h k R S L N : ℕ}
    (hk : 0 < k) (hr : 0 < R) (hn : 0 < N)
    (hc : verify d h k R S L N = true) :
    DiskBound h k ((R:ℝ)/128) ((S:ℝ)/128) ((L:ℝ)/N) := by
  simp only [verify,Bool.and_eq_true] at hc
  have hD : 0 < scale h k R := Nat.mul_pos (Nat.mul_pos hk hr) (denominator_pos _ _)
  have hx : 0 < (R:ℝ)/128 := by positivity
  rw [DiskBound,if_neg hk.ne']
  constructor
  · apply Schur.scaled_sound hx hc.1 (A := (scale h k R:ℂ))
    intro z
    simpa using intercept_poly h k R hk z
  · intro w hw
    let z := w / ((R:ℂ)/128)
    have hz : ‖z‖ = 1 := by
      have he : ‖(R:ℂ)/128‖ = (R:ℝ)/128 := by
        rw [← show (((R:ℝ)/128:ℝ):ℂ) = ((R:ℂ)/128) by push_cast; rfl,
          Complex.norm_of_nonneg hx.le]
      rw [show z = w / ((R:ℂ)/128) from rfl,norm_div,hw,he,div_self hx.ne']
    have he : (R:ℂ)/128*z = w :=
      mul_div_cancel₀ _ (div_ne_zero (by exact_mod_cast hr.ne') (by norm_num))
    have hh := Circle.cost_sound (by positivity) hc.2 hz
    rw [intercept_poly h k R hk,slope_poly h k R hk,he,
      norm_mul,norm_mul,Complex.norm_natCast] at hh
    push_cast at hh
    exact cancel_scale hD hn L S _ _ hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trial_one : verify 4 5 1 200 100 88 100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trial_three : verify 4 4 3 250 200 45 100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trial_seven : verify 4 72 7 1100 970 53 100 = true := by decide +kernel

end
end Borcea.Far.Rank
