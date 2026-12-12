import Borcea.SecondMomentOffset
import Borcea.MeanRadiusRec

/-! Transfer the two normalized H bounds to the required offset radii. -/
open Real
open Borcea.BoxCheck
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

private theorem scaled {R s h : ℝ} (hr : 0 < R) (hs : R ≤ s) (hh : s*h < 934/1000) :
    R*h < 934/1000 := by
  by_cases hp : 0 ≤ h
  · exact (mul_le_mul_of_nonneg_right hs hp).trans_lt hh
  · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge hp)).trans_lt (by norm_num)

/-- The two comparisons may use any common majorant L for the offset
and either 1 or √h as a bound on R. -/
theorem high_from_H (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss)
    (hb : 934/1000 ≤ ‖d.P.eval (d.mean_l:ℂ)‖)
    {L s : ℝ} (hu : d.mean_l ≤ L) (hs : d.R ≤ s)
    (hp : momentK m * meanH m L ((momentK m)^2 * mean_h m) < 934/1000)
    (hr : let k := (momentZ m : ℝ)/1000 * momentK m
          s*(k * meanH m L (k^2 * mean_h m) + (mean_h m)^((m:ℝ)/2)) < 934/1000) :
    False := by
  obtain ⟨_,_,hl,_,_⟩ := d.high_bounds hm hx
  have hh := mean_h_pos hm
  have hk : 0 ≤ momentK m := by unfold momentK; split_ifs <;> norm_num
  have hq : 0 ≤ (momentZ m:ℝ)/1000 := by unfold momentZ; split_ifs <;> norm_num
  apply d.high_exclude hm hx hb
  · refine (meanI_le_h m hl hu hh hk d.posR rfl).trans_lt ?_
    rw [mul_assoc]
    exact scaled d.posR d.upper.le (by rwa [one_mul])
  · rw [← mul_assoc ((momentZ m:ℝ)/1000)]
    refine (add_le_add (meanI_le_h m hl hu hh (mul_nonneg hq hk) d.posR rfl) le_rfl).trans_lt ?_
    rw [mul_assoc, ← mul_add]
    exact scaled d.posR hs hr

end
end Borcea.Offset
