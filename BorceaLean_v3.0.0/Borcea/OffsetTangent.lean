import Borcea.OffsetCenter
import Borcea.MeanRadiusTangent
import Borcea.Tangent
import Borcea.SecondMomentOffset

/-! Assembly of the two shifted disk estimates in the large mean argument. -/
open Real
namespace Borcea.Offset
noncomputable section
variable {m : ℕ} (d : Offset m)

theorem shift_range (hm : 0 < m) {l : ℝ} (hl : l = 1-d.R^2) :
    0 < l ∧ l ≤ 19/100 ∧ (1-l)*d.energy ≤ l := by
  refine ⟨by nlinarith [d.lower,d.upper], by nlinarith [d.lower], ?_⟩
  rw [hl]
  linarith only [d.energy_bound hm]

theorem low_loss_exclusion (hm : 6 ≤ m) (hx : d.loss ≤ 1/2)
    (hb : 1 - 56/100*(1-d.R^2) ≤ ‖d.P.eval 0‖)
    (hg : 19/100*(1-d.R^2) < ‖d.P.eval 0‖ - d.mass) : False := by
  let l := 1 - d.R^2
  let x := √l
  have hn : 0 < m := by omega
  obtain ⟨hl,hu,ht⟩ := d.shift_range hn (l := l) rfl
  have hu' : l < 1 := by linarith
  have hh : 0 < x := Real.sqrt_pos_of_pos hl
  have he : x^2 = l := Real.sq_sqrt hl.le
  have hd := meanI_diag hm hl hu
  have hf := meanI_half hm hl hu
  have hp := meanI_outer hm hl hu
  have hc := d.at_center hn hl hu' ht
  have hb' : 1 - 56/100*l ≤ ‖d.P.eval 0‖ := hb
  have hg' : 19/100*l < ‖d.P.eval 0‖ - d.mass := hg
  have hs : ∀ i, 1 - 13/10*x^2 ≤ ‖d.X i-(l:ℂ)‖ := by
    intro i
    rw [he]
    exact (d.root_gap hn hl.le hu' ht (by linarith : 0 < 1-13/10*l)
      (by linarith only [hc,hb',hd,hp,hl]) i).le
  have hj := d.centroid_estimate hm hx (l := l) rfl
  have hprod := d.product_gap hn hl.le hu' ht (by positivity : 0 < x/2)
    (by change meanI m l (√l/2) + d.mass < _; linarith only [hc,hg',hd,hf,hl])
  have hz := d.log_on_circle hm hl.le hu ht hh he
    (by change _ ≤ _ - meanI m l (√l/2); linarith only [hb',hc,hf,hd])
  have hcent : ‖∑ i, (d.X i-(l:ℂ))‖ ≤ (↑(m+1:ℕ):ℝ)*(d.R*√2*min (x^2) (1/12)) := by
    rw [Nat.cast_succ,he]
    exact hj
  have hlog : ∀ p : ℂ, ‖p-(l:ℂ)‖ = x/2 → ‖∑ i, (p-d.X i)⁻¹‖ ≤ (↑(m+1:ℕ):ℝ)*(3*x^6) := by
    rw [Nat.cast_succ]
    exact hz
  have h := Tangent.exclude (z := d.z) (Nat.succ_pos m) d.lower d.upper hh he hcent hs hprod hlog
  rw [Nat.cast_succ] at h
  exact (not_lt_of_ge d.costs) h

theorem high_center (hm : 6 ≤ m) (hx : 1/2 ≤ d.loss)
    (hb : 1-2/81-25/1000 ≤ ‖d.P.eval 0‖) :
    934/1000 ≤ ‖d.P.eval (d.mean_l:ℂ)‖ := by
  obtain ⟨ht,_,hl,hu,_⟩ := d.high_bounds hm hx
  rcases hl.eq_or_lt with he | he
  · rw [← he, Complex.ofReal_zero]
    linarith
  have hc := d.at_center (by omega) he (by linarith) ht
  linarith [meanI_diag hm he hu]

end
end Borcea.Offset
