import Borcea.SecondMomentRadii
import Borcea.MeanRadiusFinite
import Borcea.OffsetLarge

/-! The large-loss branch, combining all degrees and both comparison radii. -/
open Real
open Borcea.BoxCheck
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

/-- The energy and two reciprocal moments eliminate the entire large-loss
case once the constant coefficient estimate has been transferred to l. -/
theorem high_loss_exclusion (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss)
    (hb : 934/1000 ≤ ‖d.P.eval (d.mean_l:ℂ)‖) : False := by
  by_cases hn : m ≤ 15
  · obtain ⟨ha,hb'⟩ := meanH_finite hm hn
    exact d.high_from_H hm hx hb (d.high_offset hm).1 (d.high_bounds hm hx).2.2.2.2 ha hb'
  · have hl : 16 ≤ m := by omega
    let L := 1 - (81/100)/mean_h m
    have hu : d.mean_l ≤ L := by
      have hR : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hR (mean_h_pos hm).le) _
    have hK : momentK m = 894/1000 := by simp only [momentK, if_neg (by omega : ¬m < 10),
      if_neg (by omega : ¬m < 16)]
    have hk : (momentZ m : ℝ)/1000 * momentK m = 894/1000*(88/100) := by
      rw [momentZ, hK, if_neg (by omega : ¬m < 10), if_neg (by omega : ¬m < 16)]
      norm_num
    obtain ⟨ha,hb'⟩ := meanH_large hl (h := mean_h m) (l := L) rfl rfl
    apply d.high_from_H hm hx hb hu d.upper.le
    · rw [hK]
      linarith only [ha]
    · dsimp only
      rw [hk, one_mul]
      linarith only [hb']

end
end Borcea.Offset
