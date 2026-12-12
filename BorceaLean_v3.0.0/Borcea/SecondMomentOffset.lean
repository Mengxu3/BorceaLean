import Borcea.SecondMoment
import Borcea.OffsetDisk

/-! The offset, mass and radius estimates in Section 2 for loss at least 1/2. -/
open Real
open Borcea.BoxCheck
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

def mean_h (m : ℕ) : ℝ := 1-1/(2*(m:ℝ))
def mean_l := 1-d.R^2/mean_h m

theorem mean_h_pos (hm : 6 ≤ m) : 0 < mean_h m := by
  have hm' : 6 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold mean_h
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem mean_h_le : mean_h m ≤ 1 := sub_le_self _ (by positivity)

theorem high_energy (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss) :
    d.R^2*(1+d.energy) ≤ mean_h m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [d.loss_eq (by omega)] at hx
  unfold mean_h
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [hx]

theorem high_offset (hm : 6 ≤ m) : d.mean_l ≤ momentL m ∧ momentL m ≤ 19/100 := by
  have hh := mean_h_pos hm
  have hR : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
  have he : 81/100 ≤ (81/100)/mean_h m := by
    rw [le_div_iff₀ hh]
    linarith [mean_h_le (m := m)]
  have ht : d.mean_l ≤ 1 - (81/100)/mean_h m :=
    sub_le_sub_left (div_le_div_of_nonneg_right hR hh.le) _
  rw [momentL]
  split
  · exact ⟨ht, by change 1 - (81/100)/mean_h m ≤ 19/100; linarith⟩
  · exact ⟨by linarith, le_rfl⟩

theorem high_bounds (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss) :
    (1-d.mean_l)*d.energy ≤ d.mean_l ∧ d.energy ≤ mean_h m/(81/100)-1 ∧
    0 ≤ d.mean_l ∧ d.mean_l ≤ 19/100 ∧ d.R ≤ Real.sqrt (mean_h m) := by
  have ht := d.high_energy hm hx
  have hp := mean_h_pos hm
  have hR : 81/100 ≤ d.R^2 := by nlinarith [d.lower]
  have hr : d.R^2 ≤ mean_h m := by
    linarith only [ht, mul_nonneg (sq_nonneg d.R) d.energy_nonneg]
  obtain ⟨ha,hb⟩ := d.high_offset hm
  refine ⟨?_,?_,sub_nonneg.mpr ((div_le_one hp).mpr hr),ha.trans hb,Real.le_sqrt_of_sq_le hr⟩
  · rw [mean_l, sub_sub_cancel, le_sub_iff_add_le, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hp]
    linarith only [ht]
  · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
    linarith only [ht,mul_le_mul_of_nonneg_right hR
      (add_nonneg zero_le_one d.energy_nonneg)]

theorem high_mass (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss) :
    d.mass ≤ d.R * (mean_h m)^((m:ℝ)/2) := by
  have := d.energy_nonneg
  refine (d.mass_bound (by omega)).trans (mul_le_mul_of_nonneg_left ?_ d.posR.le)
  exact Real.rpow_le_rpow (by positivity) (d.high_energy hm hx) (by positivity)

theorem high_exclude (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss)
    (hb : 934/1000 ≤ ‖d.P.eval (d.mean_l:ℂ)‖)
    (hp : meanI m d.mean_l (momentK m*d.R) < 934/1000)
    (hr : meanI m d.mean_l ((momentZ m:ℝ)/1000*(momentK m*d.R))+
      d.R*(mean_h m)^((m:ℝ)/2) < 934/1000) : False := by
  have hm' : 0 < m := by omega
  obtain ⟨he,_,hl,hu,_⟩ := d.high_bounds hm hx
  have hL := (d.high_offset hm).1
  have hl' : d.mean_l < 1 := by linarith
  have hk : 0 < momentK m := by unfold momentK; split_ifs <;> norm_num
  have hq : 0 < (momentZ m:ℝ)/1000 := by unfold momentZ; split_ifs <;> norm_num
  have hp' := mul_pos hk d.posR
  have ha (i : Fin (m+1)) : momentK m*d.R ≤ ‖d.X i-(d.mean_l:ℂ)‖ :=
    (d.root_gap hm' hl hl' he hp' (hp.trans_le hb) i).le
  have hz := d.center_gap hm' hl hl' he (mul_pos hq hp')
    ((add_le_add le_rfl (d.high_mass hm hx)).trans_lt (hr.trans_le hb))
  have hsum := d.square_shift hm' hl' he (d.mean_l:ℂ)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hsum
  have hh := exclude_offset hm d.factors d.derivative d.lower d.eps_norm
    (hsum.trans (mul_le_mul_of_nonneg_left hL (by positivity)))
    (by linarith : 93/100 ≤ ‖d.P.eval (d.mean_l:ℂ)‖) hl hL d.center ha hz.le
  exact (not_lt_of_ge d.costs) hh

end
end Borcea.Offset
