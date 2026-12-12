import Borcea.FarPairFinite
import Borcea.FarOriginBox

/-!
# Maximizing the interpolation bound on a closed variance interval

The dependence on the relative pair weight is affine. This yields the
concave quadratic in the variance used by the verifier. At ω = 0 the
variance vanishes and no division is required.
-/
namespace Borcea.Far
open Finset
noncomputable section
variable {m k h : ℕ} {W ω Vmax : ℝ}

theorem moment_order (hh : 3 ≤ h) (r : ℕ) :
    0 ≤ eMoment h r ∧ eMoment h r ≤ cMoment h r := by
  have hr : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  let b := ((h:ℝ)-2)/h
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hb' : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by linarith : 0 < (h:ℝ))]
    linarith
  change 0 ≤ 2*b^r/(((r:ℝ)+1)*((r:ℝ)+2)) ∧ _ ≤ _
  refine ⟨by positivity,le_trans (b := b^r) ?_ ?_⟩
  · rw [eMoment,div_le_iff₀ (by positivity)]
    change 2*b^r ≤ _
    have he : 2 ≤ ((r:ℝ)+1)*((r:ℝ)+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    simpa only [mul_comm (b^r)] using mul_le_mul_of_nonneg_right he (pow_nonneg hb r)
  · let f (l : ℕ) := (r.choose l:ℝ)*b^(r-l)*(1-b)^l*(2/(l+2:ℝ))
    have h₀ : f 0 = b^r := by simp [f]
    have hn := sub_nonneg.mpr hb'
    rw [← h₀]
    exact single_le_sum (f := f) (fun l _ => by unfold f; positivity) (mem_range.mpr (by omega))

theorem factor_order (m k : ℕ) (hh : 3 ≤ h) (hW : 0 ≤ W) (hw : 0 ≤ ω) :
    0 ≤ errorFactor m k h W ω 1 ∧ errorFactor m k h W ω 1 ≤ errorFactor m k h W ω 0 := by
  have hr : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hp : 0 ≤ (h:ℝ)-2 := by linarith
  unfold errorFactor chordWeight
  simp only [mix, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
  constructor
  · refine sum_nonneg fun i _ => sum_nonneg fun r _ => ?_
    have hn := (moment_order hh r).1
    positivity
  · refine sum_le_sum fun i _ => sum_le_sum fun r _ => ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (moment_order hh r).2 (by positivity)) (by positivity))
        (by positivity)

theorem factor_affine (m k h : ℕ) (W ω q : ℝ) :
    errorFactor m k h W ω q = mix q (errorFactor m k h W ω 0) (errorFactor m k h W ω 1) := by
  unfold errorFactor mix
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold chordWeight mix
  ring

def clipped (m k h : ℕ) (W ω Vmax : ℝ) :=
  if ω = 0 then 0 else
    let total := errorFactor m k h W ω 0
    let c := total - errorFactor m k h W ω 1
    let A := total - c/h
    let v := if c = 0 then Vmax else min Vmax (A*ω^2/(2*c))
    v*(A-c*v/ω^2)/2

namespace FiniteSplit
variable (d : FiniteSplit m k h)

def Ebound (_d : FiniteSplit m k h) (W ω Vmax : ℝ) := clipped m k h W ω Vmax

theorem interpolation_clipped (hW : d.W ≤ W) (hw : d.ω ≤ ω) (hV : d.V ≤ Vmax) :
    ‖d.Z-d.Z0‖ ≤ d.Ebound W ω Vmax := by
  have hs := d.interpolation_error_le hW hw
  have hn : 0 ≤ ω := le_trans (by positivity) (d.sum_x.trans hw)
  unfold Ebound clipped
  rcases hn.eq_or_lt with he | he
  · have hv : d.V = 0 := le_antisymm
      ((variance_bound d.x_center (d.sum_x.trans (hw.trans he.ge))).trans (by norm_num))
      (variance_nonneg _ _)
    rw [hv,zero_div,zero_mul] at hs
    rw [if_pos he.symm]
    exact hs
  rw [if_neg he.ne']
  let total := errorFactor m k h W ω 0
  let c := total - errorFactor m k h W ω 1
  let A := total - c/h
  obtain ⟨h₁,h₂⟩ := factor_order m k d.h_three (d.W_nonneg.trans hW) he.le
  have hc : 0 ≤ c := sub_nonneg.mpr h₂
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by have := d.h_three; omega)
  have ha : 0 ≤ A := sub_nonneg.mpr ((div_le_self hc hh).trans (sub_le_self total h₁))
  apply hs.trans
  apply le_trans _ (quadratic_cap hV hc ha he)
  rw [factor_affine]
  unfold A c total mix
  exact le_of_eq (by ring)

end FiniteSplit
end
end Borcea.Far
