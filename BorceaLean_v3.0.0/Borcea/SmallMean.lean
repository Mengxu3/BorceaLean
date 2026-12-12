import Borcea.LargeMean
import Borcea.OffsetSmall
import Borcea.OffsetSmallRadii
import Borcea.MeanCoeffSmallBase
import Borcea.SecondMomentSmall

/-! The first-moment part of Section 3. Only the remaining region of
smaller reciprocal means needs a subdivision in degrees four to six. -/
open Real
namespace Borcea
noncomputable section
variable {m : ℕ}

namespace Offset

private def E (m : ℕ) : ℝ := if m = 3 then 563/1000 else if m = 4 then 550/1000 else 459/1000
private def I (m : ℕ) : ℝ := if m = 3 then 364/1000 else if m = 4 then 209/1000 else 97/1000
private def J (m : ℕ) : ℝ := if m = 3 then 192/1000 else if m = 4 then 101/1000 else 44/1000

private theorem checks (hm : 3 ≤ m) (hu : m ≤ 5)
    {l : ℝ} (hp : 0 < l) (hl : l ≤ if m = 3 then 10/100 else 12/100) :
    E m*l < 65/100*l ∧ E m*l + I m*l < l/2+l/((m:ℝ)-1) ∧
    E m*l + I m*l ≤ 1/10 ∧ 0 ≤ smallCenter m ∧ 0 ≤ J m ∧
    smallCenter m + J m / (9/10) ≤ 57/100 ∧ l ≤ 12/100 := by
  interval_cases m <;> norm_num [E,I,J,smallCenter] at hl ⊢ <;>
    repeat' first | constructor | linarith

theorem impossible_small (d : Offset m) (hm : 3 ≤ m) (hu : m ≤ 5)
    (ht : smallThreshold m ≤ d.R) : False := by
  let l := 1 - d.R^2
  let x := √l
  have hn : 0 < m := by omega
  obtain ⟨hl,hl',hε⟩ := d.shift_range hn (l := l) rfl
  have hR := d.posR
  have hU : l < 1 := by linarith
  have hlm := d.small_lambda ht
  have hx : 0 < x := Real.sqrt_pos_of_pos hl
  have he : x^2 = l := Real.sq_sqrt hl.le
  obtain ⟨hE,hI,hA,hc,hJ,hch,h12⟩ := checks hm hu hl hlm
  obtain ⟨hd,hj⟩ := smallE_and_J hm hu d.posR (l := l) rfl hl.le hlm
  change smallE m d.R + meanI m l l ≤ E m*l at hd
  change (l+(7/10*x)^2/(1-l))^((m:ℝ)/2) ≤ J m*x at hj
  obtain ⟨hp,hi⟩ := meanI_small hm hu hl.le hlm
  rw [show 7/10*x = 7*x/10 by ring] at hj
  change meanI m l (7/10*x) ≤ I m*l at hi
  rw [show 7/10*x = 7*x/10 by ring] at hi
  obtain ⟨h0,h1⟩ := d.small_base hm hu
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 := div_nonneg d.energy_nonneg (by linarith : 0 ≤ (m:ℝ)-1)
  have h3 : l ≤ (1-d.R^2)/d.R^2 := le_div_self hl.le (by positivity) (by nlinarith [d.upper])
  have h4 := div_le_div_of_nonneg_right h3 (by linarith : 0 ≤ (m:ℝ)-1)
  have h5 : l/2 ≤ 1-d.R := by unfold l; linarith [sq_nonneg (1-d.R)]
  have hb := d.at_center hn hl hU hε
  have hsep : ∀ i, 1-145/100*x^2 ≤ ‖d.X i-(l:ℂ)‖ := by
    intro i
    rw [he]
    exact (d.root_gap hn hl.le hU hε (by linarith : 0 < 1-145/100*l)
      (by linarith only [hp,hb,h0,h2,hd,hE]) i).le
  have hprod := d.product_gap hn hl.le hU hε (by positivity : 0 < 7*x/10)
    (by linarith only [hi,hb,h1,h4,h5,hd,hI])
  have hlog := d.small_log hn hl.le hU hε hx hJ
    (by linarith only [hi,h0,hb,h2,hd,hA]) hj
  have hcent := d.small_centroid hm hu ht hx he
  rw [he] at hcent
  have hc' : ‖∑ i, (d.X i-(l:ℂ))‖ ≤ (↑(m+1:ℕ):ℝ)*(smallCenter m*x) := by
    rw [Nat.cast_succ]
    exact hcent
  have hh : ∀ p : ℂ, ‖p-(l:ℂ)‖ = 7*x/10 →
      ‖∑ i, (p-d.X i)⁻¹‖ ≤ (↑(m+1:ℕ):ℝ)*(J m/(9/10)*x) := by
    rw [Nat.cast_succ]
    exact hlog
  have h := Tangent.exclude_small (z := d.z) (Nat.succ_pos m) d.lower d.upper hx he
    (he.trans_le h12) hc (by positivity : 0 ≤ J m / (9/10)) hch hc' hsep hprod hh
  rw [Nat.cast_succ] at h
  exact (not_lt_of_ge d.costs) h

end Offset

theorem Residual.small_mean_lt (r : Residual m) (hu : m ≤ 5) :
    r.R < smallThreshold m := by
  by_contra! h
  have hl := (smallThreshold_ge m).trans h
  exact (r.offset hl).impossible_small r.degree hu h

theorem Residual.all_mean_lt (r : Residual m) :
    r.R < if m ≤ 5 then smallThreshold m else 9/10 := by
  split
  · exact r.small_mean_lt (by assumption)
  · exact r.mean_lt_nine_tenths (by omega)

end
end Borcea
