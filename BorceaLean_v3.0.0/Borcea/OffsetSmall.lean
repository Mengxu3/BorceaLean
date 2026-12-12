import Borcea.OffsetCenter
import Borcea.OffsetSetup

/-! The smaller degrees use the real-part bound on the centered factors
in place of the total loss estimate. -/
open Real
namespace Borcea
noncomputable section
variable {m : ℕ}

def smallThreshold (m : ℕ) : ℝ := if m = 3 then 95/100 else 94/100

def smallCenter (m : ℕ) : ℝ := if m = 3 then 355/1000 else if m = 4 then 432/1000 else 471/1000

theorem smallThreshold_ge (m : ℕ) : 9/10 ≤ smallThreshold m := by
  unfold smallThreshold
  split <;> norm_num

namespace Offset
variable (d : Offset m)

theorem eps_lower (j : Fin m) :
    1-((m:ℝ)-1)*(1/d.R-1) ≤ ‖1+d.ε j‖ := by
  let f := fun i => 1/d.R-(1+d.ε i).re
  have h (i) : 0 ≤ f i := sub_nonneg.mpr ((Complex.re_le_norm _).trans (d.eps_norm i))
  have hs : ∑ i, f i = (m:ℝ)*(1/d.R-1) := by
    unfold f
    rw [Finset.sum_sub_distrib,← Complex.re_sum, Finset.sum_add_distrib,d.centered]
    simp
    ring
  have hu := (Finset.single_le_sum (f := f) (fun i _ => h i) (Finset.mem_univ j)).trans_eq hs
  unfold f at hu
  linarith only [hu, Complex.re_le_norm (1+d.ε j)]

theorem small_lambda (ht : smallThreshold m ≤ d.R) :
    1-d.R^2 ≤ if m = 3 then 10/100 else 12/100 := by
  unfold smallThreshold at ht
  split <;> split at ht <;> first | contradiction | nlinarith

theorem small_scalar (hm : 3 ≤ m) (hu : m ≤ 5) (ht : smallThreshold m ≤ d.R)
    {x : ℝ} (he : x^2 = 1-d.R^2) :
    x ≤ smallCenter m*(1-((m:ℝ)-1)*(1/d.R-1)) := by
  have h₁ := d.small_lambda ht
  have h₂ : 1/d.R ≤ 1/smallThreshold m :=
    one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num) (smallThreshold_ge _)) ht
  rw [← he] at h₁
  interval_cases m <;> norm_num [smallCenter,smallThreshold] at h₁ h₂ ⊢
  · have : x ≤ 317/1000 := by nlinarith
    linarith
  · have : x ≤ 347/1000 := by nlinarith
    linarith
  · have : x ≤ 347/1000 := by nlinarith
    linarith

theorem small_centroid (hm : 3 ≤ m) (hu : m ≤ 5) (ht : smallThreshold m ≤ d.R)
    {x : ℝ} (hx : 0 < x) (he : x^2 = 1-d.R^2) :
    ‖∑ i, (d.X i-((x^2:ℝ):ℂ))‖ ≤ ((m:ℝ)+1)*(smallCenter m*x) := by
  have hn : 0 < m := by omega
  have hc : 0 ≤ smallCenter m := by unfold smallCenter; split_ifs <;> norm_num
  have ha (j : Fin m) : x ≤ smallCenter m * ‖1+d.ε j‖ :=
    (d.small_scalar hm hu ht he).trans (mul_le_mul_of_nonneg_left (d.eps_lower j) hc)
  have hb (j : Fin m) :
      x*‖((1-‖d.Q j‖^2:ℝ):ℂ)/(1+d.ε j)‖ ≤ smallCenter m*(1-‖d.Q j‖^2) := by
    rw [norm_div, Complex.norm_of_nonneg (d.loss_term j),← mul_div_assoc,
      div_le_iff₀ (norm_pos_iff.mpr (d.eps_ne j))]
    linarith only [mul_le_mul_of_nonneg_right (ha j) (d.loss_term j)]
  have hf : d.loss ≤ (m:ℝ)*x^2 := by
    rw [d.loss_eq hn,he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_nonneg (sq_nonneg d.R) d.energy_nonneg]
  have hd := congrArg norm (d.centroid_identity he)
  rw [norm_mul,Complex.norm_natCast,norm_mul,norm_neg,
      show ‖(m:ℂ)+1‖ = (m:ℝ)+1 by
        rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
          Complex.norm_of_nonneg (by positivity)]] at hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  rw [hd]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ m+1)).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hw := hs.trans (mul_le_mul_of_nonneg_left hf hc)
  apply le_of_mul_le_mul_left _ hx
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ m+1)]

theorem small_log (hm : 0 < m) {l x H : ℝ} (hl : 0 ≤ l) (hu : l < 1)
    (ht : (1-l)*d.energy ≤ l) (hx : 0 < x) (hh : 0 ≤ H)
    (hc : 9/10 ≤ ‖d.P.eval (l:ℂ)‖ - meanI m l (7*x/10))
    (hd : (l+(7*x/10)^2/(1-l))^((m:ℝ)/2) ≤ H*x)
    (p : ℂ) (hp : ‖p-(l:ℂ)‖ = 7*x/10) :
    ‖∑ i, (p-d.X i)⁻¹‖ ≤ ((m:ℝ)+1)*(H/(9/10)*x) := by
  have hs := d.disk hm hl hu ht (by positivity : 0 < 7*x/10) hp.le
  rw [norm_sub_rev] at hs
  have hb : 9/10 ≤ ‖d.P.eval p‖ := by
    linarith [norm_sub_norm_le (d.P.eval (l:ℂ)) (d.P.eval p)]
  have hv : 0 < ‖d.P.eval p‖ := by linarith
  have he := d.deriv_bound hm hl hu ht p
  rw [hp] at he
  apply le_of_mul_le_mul_right _ hv
  rw [BoxCheck.first_moment d.factors (norm_pos_iff.mp hv), mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [hd,mul_le_mul_of_nonneg_left hb (show 0 ≤ H*x by positivity)]

end Offset
end
end Borcea
