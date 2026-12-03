import Borcea.Step13

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace Borcea
noncomputable section
set_option maxErrors 1000
set_option maxHeartbeats 3000000

/-! Small-scale branch: finite quantitative estimates, local analytic zero counting,
and the normalized small-scale exclusion theorem. Proof scripts are uncompiled. -/

-- Uniform logarithmic lower bound when the distance is just below one.
theorem small_log_lower14 (s e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hs : 1-e ≤ s) : -2*e ≤ Real.log s := by
  have hs0 : 0 < s := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
  rw [Real.log_inv] at h
  have h1 : s⁻¹ ≤ 1+2*e := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hs0).2
    have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+2*e by linarith)
    have h2 := mul_nonneg he (show 0 ≤ 1-2*e by linarith)
    nlinarith only [hp,h2]
  linarith only [h,h1]

-- The square-root loss works for arbitrarily large radii, not only bounded ones.
theorem small_radial_loss14 (s : ℝ) (hs : 0 ≤ s) :
    (s-1)^2/(1+s) ≤ 2*(Real.sqrt s-1)^2 := by
  have ht := Real.sq_sqrt hs
  have hp : (Real.sqrt s+1)^2 ≤ 2*(1+s) := by
    nlinarith only [ht,sq_nonneg (Real.sqrt s-1)]
  apply (div_le_iff₀ (show 0 < 1+s by linarith)).2
  have h := mul_le_mul_of_nonneg_left hp (sq_nonneg (Real.sqrt s-1))
  have he : (s-1)^2 = (Real.sqrt s-1)^2*(Real.sqrt s+1)^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith only [ht]
  rw [he]
  nlinarith only [h]

theorem small_radius_sqrt_loss14 (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 9/16) :
    1/16 ≤ (Real.sqrt s-1)^2 := by
  have hsq := Real.sq_sqrt hs
  have hp : Real.sqrt s ≤ 3/4 := by
    by_contra! hn
    have hm := mul_pos (sub_pos.mpr hn) (show 0 < Real.sqrt s+3/4 by positivity)
    nlinarith only [hm,hsq,h]
  have hm := mul_nonneg (show 0 ≤ 3/4-Real.sqrt s by linarith)
    (show 0 ≤ 5/4-Real.sqrt s by linarith)
  nlinarith only [hm]

-- Radius shift, retaining half of the square-root loss uniformly.
theorem small_shift_log14 (y v : ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1/64) (hv : ‖v‖ ≤ 1)
    (hdir : y ≠ 0 → v = unitDirection7 y)
    (hne : y-(b:ℂ) ≠ 0) :
    Real.log ‖y-(b:ℂ)‖ + (Real.sqrt ‖y-(b:ℂ)‖-1)^2/2 ≤
      ‖y‖-1-b*v.re+b^2 := by
  let s := ‖y-(b:ℂ)‖
  let r := ‖y‖
  have hs : 0 < s := norm_pos_iff.mpr hne
  have hl := rootLogLoss_scalar12 s hs
  have hvr : v.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm v).trans hv)
  change Real.log s+(Real.sqrt s-1)^2/2 ≤ r-1-b*v.re+b^2
  by_cases hr : 1/2 ≤ r
  · have hy : y ≠ 0 := by
      intro h
      simp [r,h] at hr <;> norm_num at hr
    have ht := directional_norm_upper7 (z := y) (u := (1:ℂ)) hy (by simp) b
    rw [← hdir hy] at ht
    have he : dot7 v 1 = v.re := by simp [dot7]
    rw [he,mul_one] at ht
    change s ≤ r-b*v.re+b^2/(2*r) at ht
    have hd : b^2/(2*r) ≤ b^2 := (div_le_iff₀ (by linarith : 0 < 2*r)).2 (by
      have h := mul_nonneg (sq_nonneg b) (show 0 ≤ 2*r-1 by linarith)
      nlinarith only [h])
    linarith only [hl,ht,hd,sq_nonneg (Real.sqrt s-1)]
  · have ht : s ≤ r+b := by
      simpa only [s,r,Complex.norm_of_nonneg hb] using norm_sub_le y (b:ℂ)
    have hsmall : s ≤ 9/16 := by linarith
    have hsq := small_radius_sqrt_loss14 s hs.le hsmall
    have hvb := mul_le_mul_of_nonneg_left hvr hb
    linarith only [hl,ht,hsq,hvb,hb',sq_nonneg b]

-- A companion upper bound for the radius itself, allowing the same loss
-- to pay for all roots of original radius less than 1/2.
theorem small_shift_norm14 (y v : ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1/64) (hv : ‖v‖ ≤ 1)
    (hdir : y ≠ 0 → v = unitDirection7 y) :
    ‖y-(b:ℂ)‖ ≤ ‖y‖-b*v.re+b^2+32*b*(Real.sqrt ‖y-(b:ℂ)‖-1)^2 := by
  let s := ‖y-(b:ℂ)‖
  let r := ‖y‖
  have hvr : v.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm v).trans hv)
  change s ≤ r-b*v.re+b^2+32*b*(Real.sqrt s-1)^2
  by_cases hr : 1/2 ≤ r
  · have hy : y ≠ 0 := by intro h; simp [r,h] at hr <;> norm_num at hr
    have ht := directional_norm_upper7 (z := y) (u := (1:ℂ)) hy (by simp) b
    rw [← hdir hy] at ht
    have he : dot7 v 1 = v.re := by simp [dot7]
    rw [he,mul_one] at ht
    change s ≤ r-b*v.re+b^2/(2*r) at ht
    have hd : b^2/(2*r) ≤ b^2 := (div_le_iff₀ (by linarith : 0 < 2*r)).2 (by
      have h := mul_nonneg (sq_nonneg b) (show 0 ≤ 2*r-1 by linarith)
      nlinarith only [h])
    have hn : 0 ≤ 32*b*(Real.sqrt s-1)^2 := by positivity
    linarith only [ht,hd,hn]
  · have ht : s ≤ r+b := by
      simpa only [s,r,Complex.norm_of_nonneg hb] using norm_sub_le y (b:ℂ)
    have hsq := small_radius_sqrt_loss14 s (norm_nonneg _) (by linarith : s ≤ 9/16)
    have hpay := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 32*b by positivity)
    have hvb := mul_le_mul_of_nonneg_left hvr hb
    linarith only [ht,hpay,hvb,sq_nonneg b]

namespace Counterexample12

def rootDist14 (d : Counterexample12) (i : Fin d.m) : ℝ := ‖d.y i-(d.a:ℂ)‖
def critDist14 (d : Counterexample12) (j : Fin d.m) : ℝ := ‖d.w j-(d.a:ℂ)‖
def sqrtLoss14 (d : Counterexample12) : ℝ := ∑ i, (Real.sqrt (d.rootDist14 i)-1)^2
def logLoss14 (d : Counterexample12) (i : Fin d.m) : ℝ :=
  ‖d.y i‖-1-d.a*(d.v i).re+d.a^2-Real.log (d.rootDist14 i)
def scale14 (d : Counterexample12) : ℝ := (d.m:ℝ)*d.a^2

theorem scale_nonneg14 (d : Counterexample12) : 0 ≤ d.scale14 := by unfold scale14; positivity

theorem centre_gap14 (d : Counterexample12) : d.a-d.h=d.a/((d.m:ℝ)+1) := by
  unfold h realCentre8
  field_simp <;> ring

theorem critDist_lower14 (d : Counterexample12) (j : Fin d.m) :
    1-d.a/((d.m:ℝ)+1) < d.critDist14 j := by
  have ha : 0 ≤ d.a-d.h := by rw [d.centre_gap14]; exact div_nonneg d.apos.le (by positivity)
  have he : (d.h:ℂ)-d.w j = -((d.w j-(d.a:ℂ))+((d.a-d.h:ℝ):ℂ)) := by push_cast; ring
  have ht := norm_add_le (d.w j-(d.a:ℂ)) ((d.a-d.h:ℝ):ℂ)
  rw [Complex.norm_of_nonneg ha,d.centre_gap14] at ht
  have hx := d.excluded j
  rw [← show d.h=realCentre8 d.m d.a by rfl,he,norm_neg] at hx
  rw [d.centre_gap14] at hx
  change 1-d.a/((d.m:ℝ)+1) < ‖d.w j-(d.a:ℂ)‖
  linarith only [ht,hx]

theorem critDist_pos14 (d : Counterexample12) (ha : d.a ≤ 1/64) (j : Fin d.m) :
    0 < d.critDist14 j := by
  have h : d.a/((d.m:ℝ)+1) ≤ d.a := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (by
    have hp := mul_nonneg d.apos.le (show 0 ≤ (d.m:ℝ) by positivity)
    nlinarith only [hp])
  linarith only [d.critDist_lower14 j,h,ha]

-- Exact derivative at the target, proved by the product rule (rather than
-- relying on the argument order of the earlier auxiliary lemma).
theorem target_derivative_product14 {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    (targetPolynomial a y).derivative.eval a = ∏ i, (a-y i) := by
  unfold targetPolynomial
  simp [Polynomial.derivative_mul,Polynomial.eval_prod]

theorem translated_product14 (d : Counterexample12) :
    (∏ i, d.rootDist14 i)=((d.m:ℝ)+1)*∏ j, d.critDist14 j := by
  have he : (∏ i, ((d.a:ℂ)-d.y i))=((d.m:ℂ)+1)*∏ j, ((d.a:ℂ)-d.w j) :=
    (target_derivative_product14 (d.a:ℂ) d.y).symm.trans (derivative_eval_product9 _ _ _ d.factor _)
  have hn := congrArg norm he
  simp only [norm_prod,degree_norm,norm_sub_rev (d.a:ℂ)] at hn
  exact hn

theorem rootDist_pos14 (d : Counterexample12) (ha : d.a ≤ 1/64) (i : Fin d.m) :
    0 < d.rootDist14 i := by
  have hp : 0 < ∏ j, d.critDist14 j := Finset.prod_pos (fun j _ => d.critDist_pos14 ha j)
  have hr : 0 < ∏ j, d.rootDist14 j := by rw [d.translated_product14]; positivity
  have hne : d.rootDist14 i ≠ 0 := (Finset.prod_ne_zero_iff.mp hr.ne') i (Finset.mem_univ _)
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

theorem translated_log_product14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    (∑ i, Real.log (d.rootDist14 i))=Real.log ((d.m:ℝ)+1)+∑ j, Real.log (d.critDist14 j) := by
  rw [← Real.log_prod Finset.univ d.rootDist14 (fun i _ => (d.rootDist_pos14 ha i).ne'),
    d.translated_product14, Real.log_mul (by positivity : (d.m:ℝ)+1≠0)
      (Finset.prod_pos (fun j _ => d.critDist_pos14 ha j)).ne',
    Real.log_prod Finset.univ d.critDist14 (fun j _ => (d.critDist_pos14 ha j).ne')]

theorem translated_log_lower14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    Real.log ((d.m:ℝ)+1)-2*d.a ≤ ∑ i, Real.log (d.rootDist14 i) := by
  have he : 0 ≤ d.a/((d.m:ℝ)+1) := div_nonneg d.apos.le (by positivity)
  have he' : d.a/((d.m:ℝ)+1) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2
    linarith only [ha, d.mRpos]
  have hp (j : Fin d.m) : -2*(d.a/((d.m:ℝ)+1)) ≤ Real.log (d.critDist14 j) :=
    small_log_lower14 _ _ he he' (d.critDist_lower14 j).le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hh : (d.m:ℝ)*(d.a/((d.m:ℝ)+1)) ≤ d.a := by
    have h := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (show (d.m:ℝ)*d.a ≤ d.a*((d.m:ℝ)+1) by nlinarith [d.apos.le])
    simpa only [mul_div_assoc] using h
  rw [d.translated_log_product14 ha]
  nlinarith only [hs,hh]

theorem direction_re_bound14 (d : Counterexample12) : -1 ≤ ∑ i, (d.v i).re := by
  rw [← Complex.re_sum]
  have h := (neg_le_abs (∑ i, d.v i).re).trans ((Complex.abs_re_le_norm _).trans d.direction_sum)
  linarith only [h]

theorem logLoss_point14 (d : Counterexample12) (ha : d.a ≤ 1/64) (i : Fin d.m) :
    (Real.sqrt (d.rootDist14 i)-1)^2/2 ≤ d.logLoss14 i := by
  have hne : d.y i-(d.a:ℂ)≠0 := norm_ne_zero_iff.mp (d.rootDist_pos14 ha i).ne'
  have h := small_shift_log14 (d.y i) (d.v i) d.a d.apos.le ha (d.direction_norm i) (d.direction i) hne
  unfold logLoss14 rootDist14
  linarith only [h]

theorem logLoss_nonneg14 (d : Counterexample12) (ha : d.a ≤ 1/64) (i : Fin d.m) :
    0 ≤ d.logLoss14 i := (by positivity : 0 ≤ (Real.sqrt (d.rootDist14 i)-1)^2/2).trans (d.logLoss_point14 ha i)

theorem logLoss_sum14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    (∑ i, d.logLoss14 i) ≤ 1+3*d.a+d.scale14-Real.log ((d.m:ℝ)+1) := by
  have hr : (∑ i, ‖d.y i‖)=(d.m:ℝ)+1 := by simpa [otherBudget] using d.budget
  have hdir := mul_le_mul_of_nonneg_left d.direction_re_bound14 d.apos.le
  have hl := d.translated_log_lower14 ha
  unfold logLoss14 scale14
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hr]
  linarith only [hdir,hl]

-- The first quantitative lower bound in the manuscript: m a² grows at
-- least logarithmically with the degree.
theorem scale_lower14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    Real.log ((d.m:ℝ)+1) ≤ 1+3*d.a+d.scale14 := by
  have hp : 0 ≤ ∑ i, d.logLoss14 i := Finset.sum_nonneg (fun i _ => d.logLoss_nonneg14 ha i)
  linarith only [hp,d.logLoss_sum14 ha]

theorem sqrtLoss_bound14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    d.sqrtLoss14 ≤ 2*(1+3*d.a+d.scale14) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.logLoss_point14 ha i)
  rw [← Finset.sum_div] at hs
  have hlog : 0 ≤ Real.log ((d.m:ℝ)+1) := Real.log_nonneg (by linarith [d.mRpos])
  unfold sqrtLoss14
  linarith only [hs,d.logLoss_sum14 ha,hlog]

theorem rootDist_sum14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    (∑ i, d.rootDist14 i) ≤ (d.m:ℝ)+1+4*d.a+2*d.scale14+1 := by
  have hp (i : Fin d.m) := small_shift_norm14 (d.y i) (d.v i) d.a d.apos.le ha (d.direction_norm i) (d.direction i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  change (∑ i, d.rootDist14 i) ≤ ∑ i, (‖d.y i‖-d.a*(d.v i).re+d.a^2+32*d.a*(Real.sqrt (d.rootDist14 i)-1)^2) at hs
  have hr : (∑ i, ‖d.y i‖)=(d.m:ℝ)+1 := by simpa [otherBudget] using d.budget
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hr] at hs
  change (∑ i, d.rootDist14 i) ≤ (d.m:ℝ)+1-d.a*(∑ i, (d.v i).re)+d.scale14+32*d.a*d.sqrtLoss14 at hs
  have hv := mul_le_mul_of_nonneg_left d.direction_re_bound14 d.apos.le
  have hl : 0 ≤ d.sqrtLoss14 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right (show 32*d.a ≤ 1/2 by linarith) hl
  linarith only [hs,hv,hmul,d.sqrtLoss_bound14 ha,ha]

-- Weighted radial error for all translated roots, including the target.
theorem radial_weighted14 (d : Counterexample12) (ha : d.a ≤ 1/64) :
    1+∑ i, (d.rootDist14 i-1)^2/(1+d.rootDist14 i) ≤ 1+4*(1+3*d.a+d.scale14) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => small_radial_loss14 (d.rootDist14 i) (norm_nonneg _))
  rw [← Finset.mul_sum] at hs
  change (∑ i, (d.rootDist14 i-1)^2/(1+d.rootDist14 i)) ≤ 2*d.sqrtLoss14 at hs
  linarith only [hs,d.sqrtLoss_bound14 ha]

-- The small-root count bound: the loss of a root within C a of the target
-- is at least log(1/(C a)) minus a bounded constant.
theorem logLoss_close14 (d : Counterexample12) (ha : d.a ≤ 1/64) (C : ℝ) (hC : 0<C)
    (i : Fin d.m) (hi : d.rootDist14 i ≤ C*d.a) :
    -Real.log (C*d.a)-2 ≤ d.logLoss14 i := by
  have hl := Real.log_le_log (d.rootDist_pos14 ha i) hi
  have hv : (d.v i).re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (d.direction_norm i))
  have h := mul_le_mul_of_nonneg_left hv d.apos.le
  unfold logLoss14
  linarith only [hl,h,ha,norm_nonneg (d.y i),sq_nonneg d.a]

def closeCount14 (d : Counterexample12) (C : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin d.m => d.rootDist14 i ≤ C*d.a)).card

theorem closeCount_bound14 (d : Counterexample12) (ha : d.a ≤ 1/64) (C : ℝ) (hC : 0<C) :
    (d.closeCount14 C:ℝ)*(-Real.log (C*d.a)-2) ≤ 1+3*d.a+d.scale14 := by
  classical
  let S := Finset.univ.filter (fun i : Fin d.m => d.rootDist14 i ≤ C*d.a)
  have hs : ∑ i ∈ S, (-Real.log (C*d.a)-2) ≤ ∑ i ∈ S, d.logLoss14 i := by
    apply Finset.sum_le_sum
    intro i hi
    exact d.logLoss_close14 ha C hC i (Finset.mem_filter.mp hi).2
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  have hsub : (∑ i ∈ S, d.logLoss14 i) ≤ ∑ i, d.logLoss14 i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => d.logLoss_nonneg14 ha i)
  have hlog : 0 ≤ Real.log ((d.m:ℝ)+1) := Real.log_nonneg (by linarith [d.mRpos])
  change (d.closeCount14 C:ℝ)*(-Real.log (C*d.a)-2) ≤ ∑ i ∈ S, d.logLoss14 i at hs
  linarith only [hs,hsub,d.logLoss_sum14 ha,hlog]

end Counterexample12

-- Generic angular identity for a barycentric row, used with the translated
-- Schur matrix. Directions at zero may be arbitrary unit vectors.
theorem angular_row_identity14 {n : ℕ}
    (p r : Fin n → ℝ) (u : Fin n → ℂ) (s : ℝ) (v : ℂ)
    (hu : ∀ i, ‖u i‖=1) (hv : ‖v‖=1)
    (hb : (∑ i, ((p i*r i:ℝ):ℂ)*u i)=(s:ℂ)*v) :
    (∑ i, p i*r i*‖u i-v‖^2)=2*((∑ i, p i*r i)-s) := by
  have hsq (i : Fin n) : ‖u i-v‖^2=2-2*dot7 (u i) v := by
    have h := norm_sq_displaced7 (u i) v 1
    simpa only [hu i,hv,one_pow,mul_one,one_mul,Complex.ofReal_one,show (1:ℝ)-2*dot7 (u i) v+1=2-2*dot7 (u i) v by ring] using h
  simp_rw [hsq,mul_sub]
  rw [Finset.sum_sub_distrib]
  have hd := congrArg (fun z : ℂ => dot7 z v) hb
  change dot7 (∑ i, ((p i*r i:ℝ):ℂ)*u i) v=dot7 ((s:ℂ)*v) v at hd
  -- `dot_sum7` is specialized to Fin, so use its coordinate proof here.
  have hsum : dot7 (∑ i, ((p i*r i:ℝ):ℂ)*u i) v = ∑ i, p i*r i*dot7 (u i) v := by
    rw [dot_sum7]
    apply Finset.sum_congr rfl
    intro i _
    exact dot_real_mul7 (p i*r i) (u i) v
  rw [hsum,dot_real_mul7,dot_self7,hv] at hd
  simp only [one_pow,mul_one] at hd
  have h1 : (∑ i, p i*r i*2)=2*(∑ i,p i*r i) := by rw [← Finset.sum_mul]; ring
  have h2 : (∑ i, p i*r i*(2*dot7 (u i) v))=2*(∑ i,p i*r i*dot7 (u i) v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1,h2,hd]

-- The radial/angle cross term is controlled by a weighted Young inequality.
theorem radial_angle_young14 (r t : ℝ) (hr : 0≤r) (ht : 0≤t) :
    |r-1| *t ≤ (r-1)^2/(1+r)+(1+r)*t^2/4 := by
  have hd : 0 < 1+r := by linarith
  suffices hmul : (1+r)*(|r-1| *t) ≤ (1+r)*((r-1)^2/(1+r)+(1+r)*t^2/4) by
    by_contra! hh
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hh hd)
  have he : (1+r)*((r-1)^2/(1+r))=(r-1)^2 := by field_simp [hd.ne']
  rw [mul_add,he]
  have h := sq_nonneg (2* |r-1| -(1+r)*t)
  rw [show (2* |r-1| -(1+r)*t)^2 = 4* |r-1|^2-4* |r-1| *((1+r)*t)+((1+r)*t)^2 by ring,sq_abs] at h
  nlinarith only [h]

-- Below radius 1/2 the weighted radial loss pays for the missing angular
-- factor. Above it the weighted angular loss already suffices.
theorem unweighted_angle14 (r t : ℝ) (hr : 0≤r) (ht : 0≤t) (ht' : t≤2) :
    t^2 ≤ 2*r*t^2+24*((r-1)^2/(1+r)) := by
  have hn : 0≤(r-1)^2/(1+r) := by positivity
  by_cases h : 1/2≤r
  · have hh := mul_nonneg (show 0≤2*r-1 by linarith) (sq_nonneg t)
    linarith only [hh,hn]
  · have h' : r<1/2 := lt_of_not_ge h
    have hl : 1/6≤(r-1)^2/(1+r) := by
      apply (le_div_iff₀ (show 0<1+r by linarith)).2
      have hp := mul_nonneg (show 0≤1/2-r by linarith) (show 0≤3/2-r by linarith)
      nlinarith only [hp,h']
    have ht2 := mul_nonneg (sub_nonneg.mpr ht') (show 0≤2+t by linarith)
    have hrt : 0≤2*r*t^2 := by positivity
    nlinarith only [hl,ht2,hrt]

-- A weighted Cauchy--Schwarz inequality, with no division by a weight.
theorem weighted_cauchy14 {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0≤p i) :
    (∑ i, p i*f i)^2 ≤ (∑ i,p i)*(∑ i,p i*(f i)^2) := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*f i)
  have he1 (i : ι) : Real.sqrt (p i)*(Real.sqrt (p i)*f i)=p i*f i := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hp i)]
  have he2 (i : ι) : (Real.sqrt (p i)*f i)^2=p i*(f i)^2 := by
    rw [mul_pow,Real.sq_sqrt (hp i)]
  have he3 (i : ι) : (Real.sqrt (p i))^2=p i := Real.sq_sqrt (hp i)
  simpa only [he1,he2,he3] using h

-- A direction that has norm one even for the translated target zero.
def unit14 (z : ℂ) : ℂ := by
  classical
  exact if z=0 then 1 else unitDirection7 z

theorem unit14_norm (z : ℂ) : ‖unit14 z‖=1 := by
  classical
  by_cases hz : z=0
  · simp [unit14,hz]
  · simp [unit14,hz,unitDirection_norm7 hz]

theorem unit14_scale (z : ℂ) : (‖z‖:ℂ)*unit14 z=z := by
  classical
  by_cases hz : z=0
  · simp [hz]
  · rw [unit14,if_neg hz,unitDirection7]
    have hn : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hn] <;> ring

namespace Counterexample12

def z14 (d : Counterexample12) (i : Fin (d.m+1)) : ℂ := allRoots8 (d.a:ℂ) d.y i-(d.a:ℂ)
def c14 (d : Counterexample12) (j : Fin d.m) : ℂ := d.w j-(d.a:ℂ)
def r14 (d : Counterexample12) (i : Fin (d.m+1)) : ℝ := ‖d.z14 i‖
def s14 (d : Counterexample12) (j : Fin d.m) : ℝ := ‖d.c14 j‖
def u14 (d : Counterexample12) (i : Fin (d.m+1)) : ℂ := unit14 (d.z14 i)
def xi14 (d : Counterexample12) (j : Fin d.m) : ℂ := unit14 (d.c14 j)
def p14 (d : Counterexample12) : SchurWeights8 d.z14 d.c14 := schurWeights_translate8 d.weights (d.a:ℂ)
def delta14 (d : Counterexample12) (j : Fin d.m) : ℝ := (∑ i,d.p14.p j i*d.r14 i)-d.s14 j
def radialError14 (d : Counterexample12) (i : Fin (d.m+1)) : ℝ := (d.r14 i-1)^2/(1+d.r14 i)
def angle14 (d : Counterexample12) (j : Fin d.m) (i : Fin (d.m+1)) : ℝ := ‖d.u14 i-d.xi14 j‖

theorem z14_zero (d : Counterexample12) : d.z14 0=0 := by simp [z14,allRoots8_zero]
theorem z14_succ (d : Counterexample12) (i : Fin d.m) : d.z14 i.succ=d.y i-(d.a:ℂ) := by simp [z14,allRoots8_succ]
theorem r14_zero (d : Counterexample12) : d.r14 0=0 := by simp [r14,d.z14_zero]
theorem r14_succ (d : Counterexample12) (i : Fin d.m) : d.r14 i.succ=d.rootDist14 i := by rw [r14,d.z14_succ]; rfl

theorem r14_sum (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ∑ i,d.r14 i ≤ (d.m:ℝ)+1+4*d.scale14 := by
  rw [Fin.sum_univ_succ,d.r14_zero,zero_add]
  simp_rw [d.r14_succ]
  linarith only [d.rootDist_sum14 ha,ha,hscale]

theorem radialError_sum14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ∑ i,d.radialError14 i ≤ 10*d.scale14 := by
  unfold radialError14
  rw [Fin.sum_univ_succ,d.r14_zero]
  norm_num
  simp_rw [d.r14_succ]
  linarith only [d.radial_weighted14 ha,ha,hscale]

theorem delta_nonneg14 (d : Counterexample12) (j : Fin d.m) : 0≤d.delta14 j :=
  sub_nonneg.mpr (schurWeights_row_norm8 d.p14 j)

theorem row_radial_sum14 (d : Counterexample12) (f : Fin (d.m+1) → ℝ) :
    (∑ j,∑ i,d.p14.p j i*f i) = ((d.m:ℝ)/((d.m:ℝ)+1))*∑ i,f i := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,d.p14.col_sum,Finset.mul_sum]

theorem row_radial_le14 (d : Counterexample12) (f : Fin (d.m+1) → ℝ) (hf : ∀ i,0≤f i) :
    (∑ j,∑ i,d.p14.p j i*f i) ≤ ∑ i,f i := by
  rw [d.row_radial_sum14]
  have hc : (d.m:ℝ)/((d.m:ℝ)+1)≤1 := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (by linarith)
  simpa using mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg (fun i _ => hf i))

theorem critical_radial_bounds14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ j,d.delta14 j)+(∑ j,|d.s14 j-1|)≤6*d.scale14 := by
  let N : ℝ := (d.m:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hc : 0≤(d.m:ℝ)/N := by positivity
  have hc' : (d.m:ℝ)/N≤1 := (div_le_iff₀ hN).2 (by dsimp [N]; linarith)
  have hs := d.r14_sum ha hscale
  have hh := mul_le_mul_of_nonneg_left hs hc
  have he : (d.m:ℝ)/N*N=(d.m:ℝ) := div_mul_cancel₀ _ hN.ne'
  have hrad : (∑ j,∑ i,d.p14.p j i*d.r14 i) ≤ (d.m:ℝ)+4*d.scale14 := by
    rw [d.row_radial_sum14]
    change (d.m:ℝ)/N*∑ i,d.r14 i ≤ _
    have h := mul_le_mul_of_nonneg_right hc' (show 0≤4*d.scale14 by positivity)
    change (d.m:ℝ)/N*∑ i,d.r14 i ≤ (d.m:ℝ)/N*(N+4*d.scale14) at hh
    rw [mul_add,he] at hh
    linarith only [hh,h]
  have hp (j : Fin d.m) : |d.s14 j-1| ≤d.s14 j-1+2*d.a/N := by
    have h := d.critDist_lower14 j
    change 1-d.a/N<d.s14 j at h
    rw [abs_le]
    have haN : 0 ≤ d.a/N := div_nonneg d.apos.le hN.le
    rw [show 2*d.a/N=2*(d.a/N) by ring]
    constructor <;> linarith only [h,haN]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hfac : (d.m:ℝ)*(2*d.a/N) ≤ 2*d.a := by
    have he' : (d.m:ℝ)*(2*d.a/N)=((d.m:ℝ)/N)*(2*d.a) := by ring
    rw [he']; simpa using mul_le_mul_of_nonneg_right hc' (show 0≤2*d.a by linarith [d.apos])
  unfold delta14
  rw [Finset.sum_sub_distrib]
  linarith only [hrad,hsum,hfac,ha,hscale]

theorem angle_le14 (d : Counterexample12) (j : Fin d.m) (i : Fin (d.m+1)) : d.angle14 j i≤2 := by
  unfold angle14 u14 xi14
  have h := norm_sub_le (unit14 (d.z14 i)) (unit14 (d.c14 j))
  simpa only [unit14_norm,show (1:ℝ)+1=2 by norm_num] using h

theorem angular_identity14 (d : Counterexample12) (j : Fin d.m) :
    ∑ i,d.p14.p j i*d.r14 i*(d.angle14 j i)^2=2*d.delta14 j := by
  have hb : (∑ i, ((d.p14.p j i*d.r14 i:ℝ):ℂ)*d.u14 i)=(d.s14 j:ℂ)*d.xi14 j := by
    calc
      _ = ∑ i,(d.p14.p j i:ℂ)*d.z14 i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.ofReal_mul,mul_assoc]
        congr 1
        exact unit14_scale (d.z14 i)
      _ = d.c14 j := (d.p14.barycentre j).symm
      _ = _ := (unit14_scale (d.c14 j)).symm
  exact angular_row_identity14 (d.p14.p j) d.r14 d.u14 (d.s14 j) (d.xi14 j)
    (fun i => unit14_norm _) (unit14_norm _) hb

theorem angular_weighted_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ j,∑ i,d.p14.p j i*d.r14 i*(d.angle14 j i)^2)≤12*d.scale14 := by
  simp_rw [d.angular_identity14]
  rw [← Finset.mul_sum]
  have h := d.critical_radial_bounds14 ha hscale
  have hn : 0≤∑ j,|d.s14 j-1| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith only [h,hn]

theorem angular_square_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ j,∑ i,d.p14.p j i*(d.angle14 j i)^2)≤264*d.scale14 := by
  have hp (j : Fin d.m) (i : Fin (d.m+1)) :
      d.p14.p j i*(d.angle14 j i)^2 ≤ 2*(d.p14.p j i*d.r14 i*(d.angle14 j i)^2)+24*(d.p14.p j i*d.radialError14 i) := by
    have h := mul_le_mul_of_nonneg_left (unweighted_angle14 (d.r14 i) (d.angle14 j i) (norm_nonneg _) (norm_nonneg _) (d.angle_le14 j i)) (d.p14.nonneg j i)
    change d.p14.p j i*(d.angle14 j i)^2 ≤ d.p14.p j i*(2*d.r14 i*(d.angle14 j i)^2+24*d.radialError14 i) at h
    nlinarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp j i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hr := d.row_radial_le14 d.radialError14 (fun i => by unfold radialError14 r14; positivity)
  linarith only [hs,hr,d.radialError_sum14 ha hscale,d.angular_weighted_bound14 ha hscale]

theorem angular_cross_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ j,∑ i,d.p14.p j i* |d.r14 i-1| *d.angle14 j i)≤79*d.scale14 := by
  have hp (j : Fin d.m) (i : Fin (d.m+1)) :
      d.p14.p j i* |d.r14 i-1| *d.angle14 j i ≤ d.p14.p j i*d.radialError14 i+
       (d.p14.p j i*(d.angle14 j i)^2+d.p14.p j i*d.r14 i*(d.angle14 j i)^2)/4 := by
    have h := mul_le_mul_of_nonneg_left (radial_angle_young14 (d.r14 i) (d.angle14 j i) (norm_nonneg _) (norm_nonneg _)) (d.p14.nonneg j i)
    change d.p14.p j i*(|d.r14 i-1| *d.angle14 j i) ≤ d.p14.p j i*(d.radialError14 i+(1+d.r14 i)*(d.angle14 j i)^2/4) at h
    nlinarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp j i))
  simp only [Finset.sum_add_distrib,← Finset.sum_div] at hs
  have hr := d.row_radial_le14 d.radialError14 (fun i => by unfold radialError14 r14; positivity)
  linarith only [hs,hr,d.radialError_sum14 ha hscale,d.angular_square_bound14 ha hscale,d.angular_weighted_bound14 ha hscale]

-- The angular L1 bound follows by Cauchy--Schwarz twice, with row weights
-- summing to one and the number of rows equal to m.
theorem angular_L1_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ j,∑ i,d.p14.p j i*d.angle14 j i)≤17*(d.m:ℝ)*d.a := by
  let b : Fin d.m → ℝ := fun j => ∑ i,d.p14.p j i*d.angle14 j i
  have hb (j : Fin d.m) : 0≤b j := Finset.sum_nonneg (fun i _ => mul_nonneg (d.p14.nonneg j i) (norm_nonneg _))
  have hrow (j : Fin d.m) : (b j)^2≤∑ i,d.p14.p j i*(d.angle14 j i)^2 := by
    have h := weighted_cauchy14 (d.p14.p j) (d.angle14 j) (d.p14.nonneg j)
    rw [d.p14.row_sum,one_mul] at h
    exact h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrow j)
  have h := sum_abs_sq12 b
  have habs (j : Fin d.m) : |b j| =b j := abs_of_nonneg (hb j)
  simp_rw [habs] at h
  have h' := mul_le_mul_of_nonneg_left (hs.trans (d.angular_square_bound14 ha hscale)) d.mRpos.le
  have hsq : (∑ j,b j)^2≤264*((d.m:ℝ)*d.a)^2 := by
    unfold scale14 at h'
    nlinarith only [h,h']
  change (∑ j,b j)≤17*(d.m:ℝ)*d.a
  by_contra! hn
  have hpos : 0<17*(d.m:ℝ)*d.a := mul_pos (mul_pos (by norm_num) d.mRpos) d.apos
  have hsum0 : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  have hp := mul_pos (sub_pos.mpr hn) (add_pos_of_nonneg_of_pos hsum0 hpos)
  have he : (∑ j,b j)^2-(17*(d.m:ℝ)*d.a)^2 = ((∑ j,b j)-17*(d.m:ℝ)*d.a)*((∑ j,b j)+17*(d.m:ℝ)*d.a) := by ring
  nlinarith only [hp,hsq,he,sq_nonneg ((d.m:ℝ)*d.a)]

-- The manuscript's key coupling: the first radial error of the translated
-- root directions is only second order, rather than first order.
theorem radial_coupling14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖∑ i, ((d.r14 i-1:ℝ):ℂ)*d.u14 i‖ ≤ 170*((d.m:ℝ)+1)*d.a^2 := by
  let f : Fin (d.m+1) → ℂ := fun i => ((d.r14 i-1:ℝ):ℂ)*d.u14 i
  let g : Fin d.m → ℂ := fun j => ((d.s14 j-1+d.delta14 j:ℝ):ℂ)*d.xi14 j
  let E : ℂ := ∑ j,∑ i, ((d.p14.p j i*(d.r14 i-1):ℝ):ℂ)*(d.u14 i-d.xi14 j)
  let c : ℝ := (d.m:ℝ)/((d.m:ℝ)+1)
  have hc : 0<c := div_pos d.mRpos (by positivity)
  have hrow (j : Fin d.m) : (∑ i,d.p14.p j i*(d.r14 i-1))=d.s14 j-1+d.delta14 j := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_one,d.p14.row_sum,delta14]
    ring
  have he : (c:ℂ)*(∑ i,f i)=E+∑ j,g j := by
    have h1 : (∑ j,∑ i,(d.p14.p j i:ℂ)*f i)=(c:ℂ)*(∑ i,f i) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,← Complex.ofReal_sum,d.p14.col_sum,← Finset.mul_sum,c]
    rw [← h1]
    unfold E g
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hh : (∑ i, ((d.p14.p j i*(d.r14 i-1):ℝ):ℂ)*d.xi14 j)=((d.s14 j-1+d.delta14 j:ℝ):ℂ)*d.xi14 j := by
      rw [← Finset.sum_mul,← Complex.ofReal_sum,hrow]
    rw [← hh,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,Complex.ofReal_mul]
    ring
  have hE : ‖E‖≤79*d.scale14 := by
    unfold E
    apply (norm_sum_le _ _).trans
    apply le_trans _ (d.angular_cross_bound14 ha hscale)
    apply Finset.sum_le_sum
    intro j _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (d.p14.nonneg j i)]
    rfl
  have hg : ‖∑ j,g j‖≤6*d.scale14 := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (d.critical_radial_bounds14 ha hscale)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    unfold g xi14
    rw [norm_mul,unit14_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have h := abs_add_le (d.s14 j-1) (d.delta14 j)
    rw [abs_of_nonneg (d.delta_nonneg14 j)] at h
    linarith only [h]
  have hn : c*‖∑ i,f i‖ ≤ 85*d.scale14 := by
    have h := norm_add_le E (∑ j,g j)
    rw [← he,norm_mul,Complex.norm_of_nonneg hc.le] at h
    linarith only [h,hE,hg]
  have hscaleEq : c*(170*((d.m:ℝ)+1)*d.a^2)=170*d.scale14 := by
    unfold c scale14
    field_simp <;> ring
  change ‖∑ i,f i‖≤170*((d.m:ℝ)+1)*d.a^2
  by_contra! hbad
  have h := mul_lt_mul_of_pos_left hbad hc
  rw [hscaleEq] at h
  linarith only [h,hn,d.scale_nonneg14]

end Counterexample12

namespace Counterexample12

-- Unweighted L1 radial estimate, still valid for arbitrarily large roots.
theorem radial_L1_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ∑ i, |d.r14 i-1| ≤ 6*((d.m:ℝ)+1)*d.a := by
  let N : ℝ := (d.m:ℝ)+1
  let p : Fin (d.m+1) → ℝ := fun i => 1+d.r14 i
  let f : Fin (d.m+1) → ℝ := fun i => |d.r14 i-1| /(1+d.r14 i)
  have hp (i : Fin (d.m+1)) : 0<p i := by dsimp [p,r14]; positivity
  have he1 (i : Fin (d.m+1)) : p i*f i= |d.r14 i-1| := by
    dsimp [p,f]
    have hne : 1+d.r14 i ≠ 0 := (hp i).ne'
    field_simp [hne] <;> ring
  have he2 (i : Fin (d.m+1)) : p i*(f i)^2=d.radialError14 i := by
    dsimp [p,f,radialError14]
    rw [div_pow,sq_abs]
    field_simp [(hp i).ne']
  have h := weighted_cauchy14 p f (fun i => (hp i).le)
  simp only [he1,he2] at h
  have hsum : (∑ i,p i)≤3*N := by
    have hs := d.r14_sum ha hscale
    have ha2 : d.a^2≤1/4 := by nlinarith [d.apos.le,ha]
    have hh := mul_le_mul_of_nonneg_left ha2 d.mRpos.le
    have hscale' : 4*d.scale14≤N := by unfold scale14; dsimp [N]; nlinarith only [hh]
    simp only [p,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    change N+∑ i,d.r14 i≤3*N
    change (∑ i,d.r14 i)≤N+4*d.scale14 at hs
    linarith only [hs,hscale']
  have hr0 : 0≤∑ i,d.radialError14 i := Finset.sum_nonneg (fun i _ => by unfold radialError14 r14; positivity)
  have hr := d.radialError_sum14 ha hscale
  have h' := mul_le_mul hsum hr hr0 (show 0≤3*N by positivity)
  have hM : (d.m:ℝ)≤N := by dsimp [N]; linarith
  have h'' := mul_le_mul_of_nonneg_right hM (show 0≤30*N*d.a^2 by positivity)
  have hsq : (∑ i,|d.r14 i-1|)^2≤30*(N*d.a)^2 := by
    unfold scale14 at h'
    nlinarith only [h,h',h'']
  change (∑ i,|d.r14 i-1|)≤6*N*d.a
  by_contra! hn
  have hpos : 0<6*N*d.a := mul_pos (mul_pos (by norm_num) (by unfold N; positivity)) d.apos
  have hsum0 : 0 ≤ ∑ i, |d.r14 i-1| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hmul := mul_pos (sub_pos.mpr hn) (add_pos_of_nonneg_of_pos hsum0 hpos)
  have he : (∑ i,|d.r14 i-1|)^2-(6*N*d.a)^2 = ((∑ i,|d.r14 i-1|)-6*N*d.a)*((∑ i,|d.r14 i-1|)+6*N*d.a) := by ring
  nlinarith only [hmul,hsq,he,sq_nonneg (N*d.a)]

theorem original_radial_L1_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ i, |‖d.y i‖-1|) ≤ 7*((d.m:ℝ)+1)*d.a := by
  have hp (i : Fin d.m) : |‖d.y i‖-1| ≤ |d.rootDist14 i-1| +d.a := by
    have ht : |‖d.y i‖-d.rootDist14 i| ≤d.a := by
      have h := abs_norm_sub_norm_le (d.y i) (d.y i-(d.a:ℂ))
      have he : d.y i-(d.y i-(d.a:ℂ))=(d.a:ℂ) := by ring
      rw [he,Complex.norm_of_nonneg d.apos.le] at h
      exact h
    calc
      _ = |(‖d.y i‖-d.rootDist14 i)+(d.rootDist14 i-1)| := by congr 1; ring
      _ ≤ |‖d.y i‖-d.rootDist14 i| + |d.rootDist14 i-1| := abs_add_le _ _
      _ ≤ _ := by linarith only [ht]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hr := d.radial_L1_bound14 ha hscale
  rw [Fin.sum_univ_succ,d.r14_zero] at hr
  simp_rw [d.r14_succ] at hr
  norm_num at hr
  nlinarith only [hs,hr,d.apos.le]

-- A convenient finite form of the small-scale hypothesis nb² ≳ log n.
theorem small_scale_diverges14 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (ha : Tendsto (fun n => (d n).a) atTop (𝓝 0)) :
    Tendsto (fun n => (d n).scale14) atTop atTop := by
  have hM : Tendsto (fun n => ((d n).m:ℝ)+1) atTop atTop := by
    have ht : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
    apply tendsto_atTop.2
    intro B
    filter_upwards [ht.eventually (eventually_ge_atTop B)] with n hn
    linarith only [hn]
  have hlog : Tendsto (fun n => Real.log (((d n).m:ℝ)+1)) atTop atTop := Real.tendsto_log_atTop.comp hM
  apply tendsto_atTop.2
  intro B
  filter_upwards [hlog.eventually (eventually_ge_atTop (B+2)),(ha.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/64))).mono (fun _ h => le_of_lt h)] with n hn hna
  have h := (d n).scale_lower14 hna
  linarith only [hn,h,hna]

end Counterexample12

-- Log-distance comparison avoids integration of the logarithm and is
-- valid whenever the comparison point is at positive distance.
theorem log_distance_compare14 (t u v : ℂ) (c : ℝ) (hc : 0<c)
    (hv : c≤‖t-v‖) (hu : t-u≠0) :
    Real.log ‖t-u‖-Real.log ‖t-v‖≤‖u-v‖/c := by
  have hp : 0<‖t-u‖ := norm_pos_iff.mpr hu
  have hq : 0<‖t-v‖ := hc.trans_le hv
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  have htri : ‖t-u‖≤‖t-v‖+‖u-v‖ := by
    calc
      ‖t-u‖=‖(t-v)+(v-u)‖ := by congr 1; ring
      _≤‖t-v‖+‖v-u‖ := norm_add_le _ _
      _=_ := by rw [norm_sub_rev v u]
  have he : ‖t-u‖/‖t-v‖-1=(‖t-u‖-‖t-v‖)/‖t-v‖ := by field_simp [hq.ne']
  rw [he] at h
  exact h.trans ((div_le_div_of_nonneg_right (by linarith only [htri]) hq.le).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hc hv))

theorem norm_distance_lower14 (t z : ℂ) : ‖z‖-‖t‖≤‖t-z‖ := by
  have h := norm_add_le (z-t) t
  rw [sub_add_cancel,norm_sub_rev z t] at h
  linarith only [h]

namespace Counterexample12

def value14 (d : Counterexample12) (t : ℂ) : ℂ := (targetPolynomial (d.a:ℂ) d.y).eval ((d.a:ℂ)+t)
def derivValue14 (d : Counterexample12) (t : ℂ) : ℂ := (targetPolynomial (d.a:ℂ) d.y).derivative.eval ((d.a:ℂ)+t)
def G14 (d : Counterexample12) (t : ℂ) : ℂ := d.value14 t/d.derivValue14 t
def L14 (d : Counterexample12) (t : ℂ) : ℂ := (∑ j, (t-d.c14 j)⁻¹)/((d.m:ℂ)+1)

theorem value_prod14 (d : Counterexample12) (t : ℂ) : d.value14 t=∏ i, (t-d.z14 i) := by
  unfold value14
  rw [target_as_full_product8]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  apply Finset.prod_congr rfl
  intro i _
  unfold z14
  ring

theorem derivValue_prod14 (d : Counterexample12) (t : ℂ) : d.derivValue14 t=((d.m:ℂ)+1)*∏ j,(t-d.c14 j) := by
  unfold derivValue14
  rw [derivative_eval_product9 _ _ _ d.factor]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold c14
  ring

theorem crit_radius14 (d : Counterexample12) (ha : d.a≤1/64) (j : Fin d.m) : 3/4≤‖d.c14 j‖ := by
  have h := d.critDist_lower14 j
  have h' : d.a/((d.m:ℝ)+1) ≤ 1/4 := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (by linarith [d.mRpos])
  change 1-d.a/((d.m:ℝ)+1)<‖d.c14 j‖ at h
  linarith only [h,h']

theorem derivValue_ne14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) : d.derivValue14 t≠0 := by
  rw [d.derivValue_prod14]
  apply mul_ne_zero (degree_complex_ne_zero d.m)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have h := norm_distance_lower14 t (d.c14 j)
  have hp : 0<‖t-d.c14 j‖ := by linarith only [h,ht,d.crit_radius14 ha j]
  exact norm_pos_iff.mp hp

theorem value_zero14 (d : Counterexample12) : d.value14 0=0 := by
  unfold value14
  rw [add_zero,target_eval_target9]

theorem value_deriv14 (d : Counterexample12) (t : ℂ) : HasDerivAt d.value14 (d.derivValue14 t) t := by
  have h := ((targetPolynomial (d.a:ℂ) d.y).hasDerivAt ((d.a:ℂ)+t)).comp t ((hasDerivAt_id' t).const_add (d.a:ℂ))
  simpa only [Function.comp_apply,mul_one,value14,derivValue14] using h

theorem derivativeValue_hasDeriv14 (d : Counterexample12) (t : ℂ) :
    HasDerivAt d.derivValue14 ((targetPolynomial (d.a:ℂ) d.y).derivative.derivative.eval ((d.a:ℂ)+t)) t := by
  have h := ((targetPolynomial (d.a:ℂ) d.y).derivative.hasDerivAt ((d.a:ℂ)+t)).comp t ((hasDerivAt_id' t).const_add (d.a:ℂ))
  simpa only [Function.comp_apply,mul_one,derivValue14] using h

theorem G_deriv_zero14 (d : Counterexample12) (ha : d.a≤1/64) : HasDerivAt d.G14 1 0 := by
  have hne := d.derivValue_ne14 ha 0 (by simp)
  have h := (d.value_deriv14 0).div (d.derivativeValue_hasDeriv14 0) hne
  rw [d.value_zero14,zero_mul,sub_zero,← pow_two,div_self (pow_ne_zero _ hne)] at h
  exact h

theorem G_diff14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) : DifferentiableAt ℂ d.G14 t := by
  exact ((d.value_deriv14 t).div (d.derivativeValue_hasDeriv14 t) (d.derivValue_ne14 ha t ht)).differentiableAt

-- The logarithmic derivative ratio is exponentially small in the degree
-- on a short backward segment oriented by the complex logarithmic slope.
theorem derivative_ratio14 (d : Counterexample12) (ha : d.a≤1/64) (t x : ℂ) (ht : ‖t‖≤1/4) :
    d.derivValue14 (t-x)/d.derivValue14 t=∏ j,(1-x*(t-d.c14 j)⁻¹) := by
  have hn (j : Fin d.m) : t-d.c14 j≠0 := by
    have h := norm_distance_lower14 t (d.c14 j)
    exact norm_pos_iff.mp (show 0<‖t-d.c14 j‖ by linarith only [h,ht,d.crit_radius14 ha j])
  apply (div_eq_iff (d.derivValue_ne14 ha t ht)).2
  rw [d.derivValue_prod14,d.derivValue_prod14]
  calc
    _=((d.m:ℂ)+1)*((∏ j,(t-d.c14 j))*(∏ j,(1-x*(t-d.c14 j)⁻¹))) := by rw [reciprocal_product t x d.c14 hn]
    _=_ := by ring

-- Direction logarithms are bounded on the fixed interior disk.
theorem dir_log_upper14 (d : Counterexample12) (t : ℂ) (ht : ‖t‖≤1/4) (i : Fin (d.m+1)) :
    Real.log ‖t-d.u14 i‖≤1 := by
  have hu : ‖d.u14 i‖=1 := unit14_norm _
  have hn := norm_distance_lower14 t (d.u14 i)
  have hp : 0<‖t-d.u14 i‖ := by linarith
  have h := Real.log_le_sub_one_of_pos hp
  have ht' := norm_sub_le t (d.u14 i)
  linarith only [h,ht',ht,hu]

theorem log_direction_coupling14 (d : Counterexample12) (t : ℂ) (ht : ‖t‖≤1/4)
    (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ i,Real.log ‖t-d.u14 i‖)-(∑ j,Real.log ‖t-d.xi14 j‖)≤1+34*(d.m:ℝ)*d.a := by
  let f : Fin (d.m+1) → ℝ := fun i => Real.log ‖t-d.u14 i‖
  let g : Fin d.m → ℝ := fun j => Real.log ‖t-d.xi14 j‖
  let c : ℝ := (d.m:ℝ)/((d.m:ℝ)+1)
  have hp (j : Fin d.m) (i : Fin (d.m+1)) : f i-g j≤2*d.angle14 j i := by
    have hu : ‖d.u14 i‖=1 := unit14_norm _
    have hv : ‖d.xi14 j‖=1 := unit14_norm _
    have h1 := norm_distance_lower14 t (d.u14 i)
    have h2 := norm_distance_lower14 t (d.xi14 j)
    have hn : t-d.u14 i≠0 := norm_pos_iff.mp (show 0<‖t-d.u14 i‖ by linarith)
    have h := log_distance_compare14 t (d.u14 i) (d.xi14 j) (1/2) (by norm_num) (by linarith) hn
    change f i-g j≤‖d.u14 i-d.xi14 j‖/(1/2) at h
    change f i-g j≤2*‖d.u14 i-d.xi14 j‖
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hp j i) (d.p14.nonneg j i)))
  have hrow (j : Fin d.m) : (∑ i,d.p14.p j i*(f i-g j))=(∑ i,d.p14.p j i*f i)-g j := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,d.p14.row_sum,one_mul]
  simp_rw [hrow] at hs
  simp only [Finset.sum_sub_distrib] at hs
  rw [d.row_radial_sum14 f] at hs
  have he (j : Fin d.m) (i : Fin (d.m+1)) : d.p14.p j i*(2*d.angle14 j i)=2*(d.p14.p j i*d.angle14 j i) := by ring
  simp_rw [he,← Finset.mul_sum] at hs
  have hf : (∑ i,f i)≤(d.m:ℝ)+1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.dir_log_upper14 t ht i)
    simpa [f,nsmul_eq_mul] using h
  have hfrac : 0≤1-c := by
    dsimp [c]
    have h : (d.m:ℝ)/((d.m:ℝ)+1)≤1 := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (by linarith)
    linarith
  have hprod := mul_le_mul_of_nonneg_left hf hfrac
  have hconst : (1-c)*((d.m:ℝ)+1)=1 := by dsimp [c]; field_simp <;> ring
  rw [hconst] at hprod
  change c*(∑ i,f i)-(∑ j,g j)≤2*(∑ j,∑ i,d.p14.p j i*d.angle14 j i) at hs
  change (∑ i,f i)-(∑ j,g j)≤1+34*(d.m:ℝ)*d.a
  linarith only [hs,hprod,d.angular_L1_bound14 ha hscale]

-- Interior subexponential bound for G=p/p'.  This is the estimate needed
-- for the Cauchy-derivative version of the uniformity argument.
theorem G_growth14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14)
    (t : ℂ) (ht : ‖t‖≤1/4) : ‖d.G14 t‖≤Real.exp (1+100*((d.m:ℝ)+1)*d.a) := by
  by_cases hval : d.value14 t=0
  · simp [G14,hval,Real.exp_nonneg]
  have hv (i : Fin (d.m+1)) : t-d.z14 i≠0 := by
    rw [d.value_prod14] at hval
    exact (Finset.prod_ne_zero_iff.mp hval) i (Finset.mem_univ _)
  have hc (j : Fin d.m) : t-d.c14 j≠0 := by
    have h := norm_distance_lower14 t (d.c14 j)
    exact norm_pos_iff.mp (show 0<‖t-d.c14 j‖ by linarith only [h,ht,d.crit_radius14 ha j])
  have hr (i : Fin (d.m+1)) : ‖d.z14 i-d.u14 i‖= |d.r14 i-1| := by
    have he : d.z14 i-d.u14 i=((d.r14 i-1:ℝ):ℂ)*d.u14 i := by
      have h : (d.r14 i:ℂ)*d.u14 i=d.z14 i := unit14_scale _
      rw [← h]
      push_cast
      ring
    rw [he,norm_mul,show ‖d.u14 i‖=1 from unit14_norm _,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hcr (j : Fin d.m) : ‖d.c14 j-d.xi14 j‖= |d.s14 j-1| := by
    have he : d.c14 j-d.xi14 j=((d.s14 j-1:ℝ):ℂ)*d.xi14 j := by
      have h : (d.s14 j:ℂ)*d.xi14 j=d.c14 j := unit14_scale _
      rw [← h]
      push_cast
      ring
    rw [he,norm_mul,show ‖d.xi14 j‖=1 from unit14_norm _,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hp (i : Fin (d.m+1)) : Real.log ‖t-d.z14 i‖-Real.log ‖t-d.u14 i‖≤2* |d.r14 i-1| := by
    have hn := norm_distance_lower14 t (d.u14 i)
    have hu : ‖d.u14 i‖=1 := unit14_norm _
    have h := log_distance_compare14 t (d.z14 i) (d.u14 i) (1/2) (by norm_num) (by linarith) (hv i)
    rw [hr] at h
    linarith only [h]
  have hq (j : Fin d.m) : Real.log ‖t-d.xi14 j‖-Real.log ‖t-d.c14 j‖≤2* |d.s14 j-1| := by
    have hn := norm_distance_lower14 t (d.xi14 j)
    have hu : ‖d.xi14 j‖=1 := unit14_norm _
    have hne : t-d.xi14 j≠0 := norm_pos_iff.mp (show 0<‖t-d.xi14 j‖ by linarith)
    have h := log_distance_compare14 t (d.xi14 j) (d.c14 j) (1/2) (by norm_num)
      (by linarith only [norm_distance_lower14 t (d.c14 j),ht,d.crit_radius14 ha j]) hne
    rw [norm_sub_rev (d.xi14 j),hcr] at h
    linarith only [h]
  have hps := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  have hqs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hps hqs
  have hlog : Real.log ‖d.G14 t‖=(∑ i,Real.log ‖t-d.z14 i‖)-Real.log ((d.m:ℝ)+1)-(∑ j,Real.log ‖t-d.c14 j‖) := by
    unfold G14
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hval) (norm_ne_zero_iff.mpr (d.derivValue_ne14 ha t ht)),d.value_prod14,d.derivValue_prod14,norm_prod,degree_norm,norm_prod]
    rw [Real.log_mul (by positivity : (d.m:ℝ)+1≠0) (Finset.prod_pos (fun j _ => norm_pos_iff.mpr (hc j))).ne',
      Real.log_prod Finset.univ _ (fun i _ => norm_ne_zero_iff.mpr (hv i)),
      Real.log_prod Finset.univ _ (fun j _ => norm_ne_zero_iff.mpr (hc j))]
    ring
  have hlog0 : 0≤Real.log ((d.m:ℝ)+1) := Real.log_nonneg (by linarith [d.mRpos])
  have hD : 0≤∑ j,d.delta14 j := Finset.sum_nonneg (fun j _ => d.delta_nonneg14 j)
  have hsmall : d.scale14≤((d.m:ℝ)+1)*d.a := by
    unfold scale14
    have hh := mul_nonneg (mul_nonneg d.mRpos.le d.apos.le) (show 0≤1-d.a by linarith)
    nlinarith only [hh,d.apos.le]
  have hM : (d.m:ℝ)*d.a≤((d.m:ℝ)+1)*d.a := by nlinarith [d.apos.le]
  have h := d.log_direction_coupling14 t ht ha hscale
  have hp := d.radial_L1_bound14 ha hscale
  have hq := d.critical_radial_bounds14 ha hscale
  have hlog' : Real.log ‖d.G14 t‖≤1+100*((d.m:ℝ)+1)*d.a := by
    linarith only [hlog,hlog0,hD,hsmall,hM,h,hp,hq,hps,hqs, mul_nonneg (show 0≤(d.m:ℝ)+1 by positivity) d.apos.le]
  have hg : 0<‖d.G14 t‖ := norm_pos_iff.mpr (div_ne_zero hval (d.derivValue_ne14 ha t ht))
  calc
    ‖d.G14 t‖=Real.exp (Real.log ‖d.G14 t‖) := (Real.exp_log hg).symm
    _≤_ := Real.exp_le_exp.mpr hlog'

end Counterexample12

-- Global quadratic exponential bound, with no branch of complex log.
theorem norm_one_sub_exp14 (z : ℂ) : ‖1-z‖≤Real.exp (-z.re+‖z‖^2/2) := by
  have hsq : ‖1-z‖^2=1-2*z.re+‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have h := sq_nonneg (‖1-z‖-1)
  have ht : ‖1-z‖≤1+(-z.re+‖z‖^2/2) := by nlinarith only [h,hsq]
  have he := Real.add_one_le_exp (-z.re+‖z‖^2/2)
  linarith only [ht,he]

namespace Counterexample12

theorem L_sum14 (d : Counterexample12) (t u : ℂ) :
    ∑ j,(u*(t-d.c14 j)⁻¹).re=((d.m:ℝ)+1)*(u*d.L14 t).re := by
  rw [← Complex.re_sum,← Finset.mul_sum]
  have hN : ((d.m:ℂ)+1)≠0 := degree_complex_ne_zero d.m
  have he : (((d.m:ℝ)+1:ℝ):ℂ)*(u*d.L14 t)=u*(∑ j,(t-d.c14 j)⁻¹) := by
    unfold L14
    push_cast
    field_simp [hN] <;> ring
  rw [← he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem derivative_ratio_decay14 (d : Counterexample12) (ha : d.a≤1/64)
    (t u : ℂ) (ht : ‖t‖≤1/4) (hu : ‖u‖=1)
    (e x : ℝ) (he : 0<e) (hL : e≤(u*d.L14 t).re) (hx : 0≤x) (hx' : x≤e/4) :
    ‖d.derivValue14 (t-(x:ℂ)*u)/d.derivValue14 t‖≤Real.exp (-((d.m:ℝ)+1)*e*x/2) := by
  let q : Fin d.m → ℂ := fun j => u*(t-d.c14 j)⁻¹
  have hq (j : Fin d.m) : ‖q j‖≤2 := by
    have hd : 1/2≤‖t-d.c14 j‖ := by linarith only [norm_distance_lower14 t (d.c14 j),d.crit_radius14 ha j,ht]
    unfold q
    rw [norm_mul,hu,one_mul,norm_inv,inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0<‖t-d.c14 j‖)).2 (by linarith)
  have hpoint (j : Fin d.m) : ‖1-(x:ℂ)*q j‖≤Real.exp (-x*(q j).re+2*x^2) := by
    have h := norm_one_sub_exp14 ((x:ℂ)*q j)
    apply h.trans
    apply Real.exp_le_exp.mpr
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_mul,Complex.norm_of_nonneg hx,mul_pow]
    have hq2 : ‖q j‖^2≤4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (hq j)) (show 0≤2+‖q j‖ by positivity)]
    have hh := mul_le_mul_of_nonneg_left hq2 (sq_nonneg x)
    linarith only [hh]
  rw [d.derivative_ratio14 ha t ((x:ℂ)*u) ht,norm_prod]
  have heq (j : Fin d.m) : 1-(x:ℂ)*u*(t-d.c14 j)⁻¹=1-(x:ℂ)*q j := by unfold q; ring
  simp_rw [heq]
  apply (prod_exp_bound12 (fun j => ‖1-(x:ℂ)*q j‖) (fun j => -x*(q j).re+2*x^2) (fun _ => norm_nonneg _) hpoint).trans
  apply Real.exp_le_exp.mpr
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hqsum : ∑ j,(q j).re=((d.m:ℝ)+1)*(u*d.L14 t).re := d.L_sum14 t u
  rw [hqsum]
  have h1 := mul_le_mul_of_nonneg_left hL (show 0≤((d.m:ℝ)+1)*x by positivity)
  have h2 := mul_le_mul_of_nonneg_left hx' (show 0≤2*(d.m:ℝ)*x by positivity)
  have h3 : 0≤e*x := mul_nonneg he.le hx
  nlinarith only [h1,h2,h3]

-- The finite analogue of the manuscript's local variation-of-constants
-- bound. A straight segment suffices, so no analytic inverse is needed.
theorem G_slope_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14)
    (t u : ℂ) (ht : ‖t‖≤1/8) (hu : ‖u‖=1) (e δ : ℝ)
    (he : 0<e) (hL : e≤(u*d.L14 t).re) (hδ : 0<δ) (hδ' : δ≤1/8) (hδe : δ≤e/4) :
    ‖d.G14 t‖≤Real.exp (1+100*((d.m:ℝ)+1)*d.a-((d.m:ℝ)+1)*e*δ/2)+2/(((d.m:ℝ)+1)*e) := by
  let N : ℝ := (d.m:ℝ)+1
  let c : ℝ := N*e/2
  let R : ℝ → ℂ := fun x => d.derivValue14 (t-(x:ℂ)*u)/d.derivValue14 t
  let F : ℝ → ℂ := fun x => d.value14 (t-(x:ℂ)*u)/d.derivValue14 t
  have hN : 0<N := by dsimp [N]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hne := d.derivValue_ne14 ha t (by linarith)
  have ht' : ‖t-(δ:ℂ)*u‖≤1/4 := by
    have h := norm_sub_le t ((δ:ℂ)*u)
    rw [norm_mul,Complex.norm_of_nonneg hδ.le,hu,mul_one] at h
    linarith only [h,ht,hδ']
  have hcont : Continuous R := by unfold R derivValue14; fun_prop
  have hf (x : ℝ) : HasDerivAt F (-u*R x) x := by
    have hs : HasDerivAt (fun z : ℂ => t-z*u) (-u) (x:ℂ) := by simpa only [one_mul] using ((hasDerivAt_id' (x:ℂ)).mul_const u).const_sub t
    have hh := ((d.value_deriv14 (t-(x:ℂ)*u)).comp (x:ℂ) hs).div_const (d.derivValue14 t)
    have h := hh.comp_ofReal
    convert h using 1 <;> (simp [F,R,Function.comp_apply] <;> ring)
  have hR (x : ℝ) (hx : x∈Icc 0 δ) : ‖R x‖≤Real.exp (-c*x) := by
    have h := d.derivative_ratio_decay14 ha t u (by linarith) hu e x he hL hx.1 (hx.2.trans hδe)
    convert h using 1 <;> (dsimp [R,c,N]; ring)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := δ)
    (fun x _ => hf x) ((continuous_const.mul hcont).intervalIntegrable _ _)
  have hF0 : F 0=d.G14 t := by simp [F,G14]
  have hFδ : F δ=d.G14 (t-(δ:ℂ)*u)*R δ := by
    unfold F G14 R
    field_simp [d.derivValue_ne14 ha _ ht',hne] <;> ring
  rw [intervalIntegral.integral_const_mul,hF0,hFδ] at hI
  have hrep : d.G14 t=d.G14 (t-(δ:ℂ)*u)*R δ+u*(∫ x in 0..δ,R x) := by linear_combination hI
  have hInt : ‖∫ x in 0..δ,R x‖≤1/c := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := R) hδ.le
    have hE : Continuous (fun x : ℝ => Real.exp (-c*x)) := by fun_prop
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hcont.norm.intervalIntegrable _ _) (hE.intervalIntegrable _ _) hR
    have hprim (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-c*y)/(-c)) (Real.exp (-c*x)) x := by
      have hh := (((hasDerivAt_id x).const_mul (-c)).exp).div_const (-c)
      convert hh using 1 <;> (simp [hc.ne'] <;> ring)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := δ) (fun x _ => hprim x) (hE.intervalIntegrable _ _)
    have h4 : (∫ x in 0..δ,Real.exp (-c*x))≤1/c := by
      rw [h3]
      simp only [mul_zero,Real.exp_zero]
      have heq : Real.exp (-c*δ)/(-c)-1/(-c)=(1-Real.exp (-c*δ))/c := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c*δ)]) hc.le
    exact h1.trans (h2.trans h4)
  have hprod : ‖d.G14 (t-(δ:ℂ)*u)*R δ‖≤Real.exp (1+100*N*d.a-c*δ) := by
    rw [norm_mul]
    have h := mul_le_mul (d.G_growth14 ha hscale _ ht') (hR δ ⟨hδ.le,le_rfl⟩) (norm_nonneg _) (Real.exp_nonneg _)
    rw [← Real.exp_add] at h
    change _≤Real.exp (1+100*N*d.a + -c*δ) at h
    convert h using 1 <;> ring
  rw [hrep]
  have h := norm_add_le (d.G14 (t-(δ:ℂ)*u)*R δ) (u*(∫ x in 0..δ,R x))
  rw [norm_mul u,hu,one_mul] at h
  have heq : 1/c=2/(N*e) := by dsimp [c]; ring
  rw [heq] at hInt
  change _≤Real.exp (1+100*N*d.a-N*e*δ/2)+2/(N*e)
  have hprod' : ‖d.G14 (t-(δ:ℂ)*u)*R δ‖≤Real.exp (1+100*N*d.a-N*e*δ/2) := by convert hprod using 1 <;> (dsimp [c]; ring)
  linarith only [h,hprod',hInt]

end Counterexample12

-- The unit direction conjugate to a nonzero complex number makes the
-- real part of its product equal to the modulus.
theorem conjugate_direction14 (z : ℂ) (hz : z≠0) :
    ∃ u : ℂ, ‖u‖=1 ∧ (u*z).re=‖z‖ := by
  let u := unit14 (star z)
  have hu : ‖u‖=1 := unit14_norm _
  have hscale : (‖z‖:ℂ)*u=star z := by simpa only [norm_star] using unit14_scale (star z)
  have he : (‖z‖:ℂ)*(u*z)=star z*z := by rw [← mul_assoc,hscale]
  have hr := congrArg Complex.re he
  change (((‖z‖:ℂ)*(u*z)).re)=(star z*z).re at hr
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hstar : (star z*z).re=‖z‖^2 := by
    simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply] <;> ring
  rw [hstar] at hr
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  have hr' : ‖z‖*((u*z).re-‖z‖)=0 := by nlinarith only [hr]
  have := (mul_eq_zero.mp hr').resolve_left hn.ne'
  exact ⟨u,hu,by linarith⟩

namespace Counterexample12

-- Cauchy's estimate at the target rules out a uniform lower bound for
-- the logarithmic slope on any fixed interior circle as a tends to zero.
theorem G_cauchy_slope14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14)
    (R e δ : ℝ) (hR : 0<R) (hR' : R≤1/8) (he : 0<e)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hδe : δ≤e/4)
    (hL : ∀ t : ℂ, ‖t‖=R → e≤‖d.L14 t‖) :
    R≤Real.exp (1+100*((d.m:ℝ)+1)*d.a-((d.m:ℝ)+1)*e*δ/2)+2/(((d.m:ℝ)+1)*e) := by
  let M : ℝ := Real.exp (1+100*((d.m:ℝ)+1)*d.a-((d.m:ℝ)+1)*e*δ/2)+2/(((d.m:ℝ)+1)*e)
  have hB : ∀ t ∈ Metric.closedBall (0:ℂ) R, ‖t‖≤1/4 := by
    intro t ht
    have h : ‖t‖≤R := by simpa [Metric.mem_closedBall,dist_zero_right] using ht
    linarith
  have hd : DifferentiableOn ℂ d.G14 (Metric.closedBall (0:ℂ) R) := by
    intro t ht
    exact (d.G_diff14 ha t (hB t ht)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ d.G14 (Metric.ball (0:ℂ) R) :=
    DiffContOnCl.mk_ball (hd.mono Metric.ball_subset_closedBall) hd.continuousOn
  have hC : ∀ t ∈ Metric.sphere (0:ℂ) R, ‖d.G14 t‖≤M := by
    intro t ht
    have ht' : ‖t‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using ht
    have hz : d.L14 t≠0 := norm_pos_iff.mp (he.trans_le (hL t ht'))
    obtain ⟨u,hu,hu'⟩ := conjugate_direction14 (d.L14 t) hz
    exact d.G_slope_bound14 ha hscale t u (ht'.le.trans hR') hu e δ he (by rw [hu']; exact hL t ht') hδ hδ' hδe
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc hC
  rw [(d.G_deriv_zero14 ha).deriv,norm_one] at hc
  have h := (le_div_iff₀ hR).mp hc
  simpa only [one_mul,M] using h

-- First-order reciprocal expansion: only the second angular moment is
-- needed later; full weak convergence of direction measures is avoidable.
def Llinear14 (d : Counterexample12) : ℂ := -(∑ j,((d.c14 j)⁻¹)^2)/((d.m:ℂ)+1)

theorem L_expansion14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) :
    ‖d.L14 t-d.L14 0-t*d.Llinear14‖≤4*‖t‖^2 := by
  have hp (j : Fin d.m) : ‖(t-d.c14 j)⁻¹+(d.c14 j)⁻¹+t*((d.c14 j)⁻¹)^2‖≤4*‖t‖^2 := by
    let c := d.c14 j
    have hc : 3/4≤‖c‖ := d.crit_radius14 ha j
    have hd : 1/2≤‖t-c‖ := by linarith only [hc,ht,norm_distance_lower14 t c]
    have hcn : c≠0 := norm_pos_iff.mp (by linarith)
    have hdn : t-c≠0 := norm_pos_iff.mp (by linarith)
    have hEq : (t-c)⁻¹+c⁻¹+t*(c⁻¹)^2=t^2/(c^2*(t-c)) := by field_simp [hcn,hdn] <;> ring
    change ‖(t-c)⁻¹+c⁻¹+t*(c⁻¹)^2‖≤_
    rw [hEq,norm_div,norm_mul,norm_pow,norm_pow]
    have hc2 : 9/16≤‖c‖^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0≤‖c‖+3/4 by positivity)]
    have hD : 1/4≤‖c‖^2*‖t-c‖ := by
      have h := mul_le_mul hc2 hd (by norm_num : 0≤(1/2:ℝ)) (sq_nonneg ‖c‖)
      linarith
    apply (div_le_iff₀ (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcn)) (norm_pos_iff.mpr hdn))).2
    have h := mul_le_mul_of_nonneg_left hD (show 0≤4*‖t‖^2 by positivity)
    nlinarith only [h]
  have hN : ((d.m:ℂ)+1)≠0 := degree_complex_ne_zero d.m
  have he : d.L14 t-d.L14 0-t*d.Llinear14 =
      (∑ j, ((t-d.c14 j)⁻¹+(d.c14 j)⁻¹+t*((d.c14 j)⁻¹)^2))/((d.m:ℂ)+1) := by
    unfold L14 Llinear14
    simp only [zero_sub,inv_neg,Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [he,norm_div]
  have hn : ‖(d.m:ℂ)+1‖=(d.m:ℝ)+1 := by simpa using degree_norm d.m (1:ℂ)
  rw [hn]
  apply (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2
  have hs := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs,sq_nonneg ‖t‖]

end Counterexample12

namespace Counterexample12

-- Inverse critical points differ from their conjugates by the radial
-- error. The original direction balance and radial estimate imply L(0)=O(a).
theorem L_zero_bound14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖d.L14 0‖≤30*d.a := by
  let N : ℝ := (d.m:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hn : ‖(d.m:ℂ)+1‖=N := by simpa [N] using degree_norm d.m (1:ℂ)
  have hp (j : Fin d.m) : ‖(d.c14 j)⁻¹-star (d.c14 j)‖≤3* |d.s14 j-1| := by
    have hs : 3/4≤‖d.c14 j‖ := d.crit_radius14 ha j
    have hne : d.c14 j≠0 := norm_pos_iff.mp (by linarith)
    rw [inverse_conjugate_error12 _ hne]
    let r := d.s14 j
    change |r⁻¹-r| ≤3* |r-1|
    have hr : 3/4≤r := hs
    have hr0 : 0<r := by linarith
    have he : r⁻¹-r=(1-r)*(1+r⁻¹) := by field_simp [hr0.ne'] <;> ring
    rw [he,abs_mul,abs_of_nonneg (show 0≤1+r⁻¹ by positivity),abs_sub_comm 1 r]
    have h := (div_le_iff₀ hr0).2 (show (1:ℝ)≤2*r by linarith)
    have hi : r⁻¹≤2 := by simpa only [one_div] using h
    calc
      _≤ |r-1| *3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _=_ := by ring
  have hsum : ‖∑ j, ((d.c14 j)⁻¹-star (d.c14 j))‖≤18*d.scale14 := by
    apply (norm_sum_le _ _).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    rw [← Finset.mul_sum] at h
    have hD : 0≤∑ j,d.delta14 j := Finset.sum_nonneg (fun j _ => d.delta_nonneg14 j)
    linarith only [h,hD,d.critical_radial_bounds14 ha hscale]
  have hc : (∑ j,d.c14 j)=(d.m:ℂ)*(d.E-(d.a:ℂ)) := by
    unfold c14 E
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [d.mCne] <;> ring
  have hnorm : ‖∑ j,d.c14 j‖≤ d.a+1+7*N*d.a+(d.m:ℝ)*d.a := by
    rw [hc,norm_mul,Complex.norm_natCast]
    have h := (norm_sub_le d.E (d.a:ℂ)).trans (add_le_add d.root_centroid_bound (le_of_eq (Complex.norm_of_nonneg d.apos.le)))
    have hh := mul_le_mul_of_nonneg_left h d.mRpos.le
    have he : (d.m:ℝ)*((d.a+1)/(d.m:ℝ)+d.radial+d.a)=d.a+1+(∑ i, |‖d.y i‖-1|)+(d.m:ℝ)*d.a := by
      unfold radial
      field_simp [d.mRpos.ne'] <;> ring
    rw [he] at hh
    exact hh.trans (by linarith only [d.original_radial_L1_bound14 ha hscale])
  have hstar : ‖∑ j,star (d.c14 j)‖=‖∑ j,d.c14 j‖ := by
    have he : (∑ j,star (d.c14 j))=star (∑ j,d.c14 j) := by
      exact (map_sum (starAddEquiv : ℂ ≃+ ℂ) _ _).symm
    rw [he,norm_star]
  have htotal : ‖∑ j,(d.c14 j)⁻¹‖≤18*d.scale14+d.a+1+7*N*d.a+(d.m:ℝ)*d.a := by
    have he : (∑ j,(d.c14 j)⁻¹)=(∑ j,((d.c14 j)⁻¹-star (d.c14 j)))+∑ j,star (d.c14 j) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [he]
    have h := norm_add_le (∑ j,((d.c14 j)⁻¹-star (d.c14 j))) (∑ j,star (d.c14 j))
    rw [hstar] at h
    linarith only [h,hsum,hnorm]
  unfold L14
  simp only [zero_sub,inv_neg,Finset.sum_neg_distrib,norm_div,norm_neg,hn]
  apply (div_le_iff₀ hN).2
  have h1 : d.scale14≤N*d.a^2 := by unfold scale14; dsimp [N]; nlinarith [sq_nonneg d.a]
  have h2 : N*d.a^2≤N*d.a := by
    have hh := mul_nonneg d.apos.le (show 0≤1-d.a by linarith)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) hN.le
  have h3 : 1≤N*d.a := by linarith only [hscale,h1,h2]
  have h4 : (d.m:ℝ)*d.a≤N*d.a := by dsimp [N]; nlinarith [d.apos.le]
  have h5 : d.a≤N*d.a := by dsimp [N]; have hh := mul_nonneg d.mRpos.le d.apos.le; nlinarith only [hh]
  nlinarith only [htotal,h1,h2,h3,h4,h5]

-- A nonzero limiting second moment would bound L away from zero on a
-- fixed small circle. Cauchy's estimate then contradicts G'(0)=1.
theorem Llinear_limit14 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (ha : Tendsto (fun n => (d n).a) atTop (𝓝 0)) :
    Tendsto (fun n => (d n).Llinear14) atTop (𝓝 0) := by
  have hscale := small_scale_diverges14 d hm ha
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hN : Tendsto (fun n => ((d n).m:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hmR.eventually (eventually_ge_atTop B)] with n hn
    linarith only [hn]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let R : ℝ := min (1/8) (ε/16)
  let e : ℝ := ε*R/2
  let δ : ℝ := min (1/8) (e/4)
  have hR : 0<R := lt_min (by norm_num) (by positivity)
  have hR8 : R≤1/8 := min_le_left _ _
  have hRe : R≤ε/16 := min_le_right _ _
  have he : 0<e := by dsimp [e]; positivity
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ8 : δ≤1/8 := min_le_left _ _
  have hδe : δ≤e/4 := min_le_right _ _
  have hsmall : Filter.Eventually (fun n : ℕ => (d n).a ≤ min (1/64) (min (ε*R/120) (e*δ/400))) atTop := by
    have hpos : 0< min (1/64) (min (ε*R/120) (e*δ/400)) := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    exact (ha.eventually (eventually_lt_nhds hpos)).mono (fun _ h => h.le)
  have hs : Filter.Eventually (fun n : ℕ => 1≤(d n).scale14) atTop := hscale.eventually (eventually_ge_atTop 1)
  have hlarge : Filter.Eventually (fun n : ℕ => max (8/(e*δ)) (max (64/(e*δ*R)) (8/(e*R))) ≤ ((d n).m:ℝ)+1) atTop :=
    hN.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall,hs,hlarge] with n han hsn hln
  let z := d n
  let N : ℝ := (z.m:ℝ)+1
  have hNp : 0<N := by dsimp [N]; positivity
  change dist z.Llinear14 0<ε
  rw [dist_zero_right]
  by_contra! hbad
  have hza : z.a≤1/64 := han.trans (min_le_left _ _)
  have hza' : z.a≤ε*R/120 := han.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hza'' : z.a≤e*δ/400 := han.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hzero := z.L_zero_bound14 hza hsn
  have hL (t : ℂ) (ht : ‖t‖=R) : e≤‖z.L14 t‖ := by
    have hx := z.L_expansion14 hza t (ht.le.trans (hR8.trans (by norm_num)))
    rw [ht] at hx
    have htri : ‖t*z.Llinear14‖≤‖z.L14 t‖+‖z.L14 0‖+‖z.L14 t-z.L14 0-t*z.Llinear14‖ := by
      have h := norm_sub_le (z.L14 t-z.L14 0) (z.L14 t-z.L14 0-t*z.Llinear14)
      have h' := norm_sub_le (z.L14 t) (z.L14 0)
      rw [show z.L14 t-z.L14 0-(z.L14 t-z.L14 0-t*z.Llinear14)=t*z.Llinear14 by ring] at h
      linarith only [h,h']
    rw [norm_mul,ht] at htri
    have h1 := mul_le_mul_of_nonneg_left hbad hR.le
    have h2 := mul_le_mul_of_nonneg_right hRe (show 0≤4*R by positivity)
    dsimp [e]
    nlinarith only [htri,hx,hzero,hza',h1,h2]
  have hC := z.G_cauchy_slope14 hza hsn R e δ hR hR8 he hδ hδ8 hδe hL
  change R≤Real.exp (1+100*N*z.a-N*e*δ/2)+2/(N*e) at hC
  have hn1 : 8/(e*δ)≤N := (le_max_left _ _).trans hln
  have hn2 : 64/(e*δ*R)≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hln)
  have hn3 : 8/(e*R)≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hln)
  have hh1 := (div_le_iff₀ (mul_pos he hδ)).1 hn1
  have hh2 := (div_le_iff₀ (by positivity : 0<e*δ*R)).1 hn2
  have hh3 := (div_le_iff₀ (mul_pos he hR)).1 hn3
  have hmul := mul_le_mul_of_nonneg_left hza'' (show 0≤100*N by positivity)
  have hExp : 1+100*N*z.a-N*e*δ/2≤-(e*δ/8)*N := by nlinarith only [hmul,hh1]
  have hExp' := (Real.exp_le_exp.mpr hExp).trans (intermediate_exp_inv13 (e*δ/8) N (by positivity) hNp)
  have htail : (1/(e*δ/8))*(1/N)≤R/8 := by
    have hden : 0<(e*δ/8)*N := by positivity
    rw [show (1/(e*δ/8))*(1/N)=1/((e*δ/8)*N) by ring]
    apply (div_le_iff₀ hden).2
    nlinarith only [hh2]
  have hrem : 2/(N*e)≤R/4 := (div_le_iff₀ (mul_pos hNp he)).2 (by nlinarith only [hh3])
  linarith only [hC,hExp',htail,hrem,hR]

end Counterexample12


namespace Counterexample12

-- A pointwise first-order expansion of the translated root direction.
theorem direction_shift_error14 (d : Counterexample12) (ha : d.a ≤ 1/64) (i : Fin d.m) :
    ‖d.u14 i.succ - d.v i + (d.a:ℂ)*(1-d.v i*((d.v i).re:ℂ))‖ ≤
      3*d.a^2+6*d.a* |d.rootDist14 i-1| +64*(Real.sqrt (d.rootDist14 i)-1)^2 := by
  let r := ‖d.y i‖
  let s := d.rootDist14 i
  let v := d.v i
  let u := d.u14 i.succ
  let a := d.a
  have ha0 : 0≤a := d.apos.le
  have hv : ‖v‖≤1 := d.direction_norm i
  have hu : ‖u‖=1 := unit14_norm _
  have hs0 : 0<s := d.rootDist_pos14 ha i
  have hrad : |r-s| ≤a := by
    have h := abs_norm_sub_norm_le (d.y i) (d.y i-(a:ℂ))
    rw [show d.y i-(d.y i-(a:ℂ))=(a:ℂ) by ring,Complex.norm_of_nonneg ha0] at h
    exact h
  have hunit : ‖1-v*(v.re:ℂ)‖≤2 := by
    have h := norm_sub_le (1:ℂ) (v*(v.re:ℂ))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
    have hre := (Complex.abs_re_le_norm v).trans hv
    have hprod := mul_le_mul hv hre (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    linarith only [h,hprod]
  change ‖u-v+(a:ℂ)*(1-v*(v.re:ℂ))‖≤3*a^2+6*a* |s-1| +64*(Real.sqrt s-1)^2
  by_cases hr : 1/2≤r
  · have hy : d.y i≠0 := norm_pos_iff.mp (show 0<‖d.y i‖ by change 0<r; linarith)
    have hv1 : ‖v‖=1 := by dsimp [v]; rw [d.direction i hy]; exact unitDirection_norm7 hy
    have hys : (s:ℂ)*u=(r:ℂ)*v-(a:ℂ) := by
      calc
        _ = d.z14 i.succ := by change ((d.rootDist14 i:ℝ):ℂ)*d.u14 i.succ = _; rw [← d.r14_succ i]; exact unit14_scale _
        _ = _ := by rw [d.z14_succ,d.root_direction i]
    have hs : 1/3≤s := by
      have hh := (abs_le.mp hrad).2
      change a≤1/64 at ha
      linarith only [hh,hr,ha]
    have hhi : s≤r-a*v.re+a^2 := by
      have hh := directional_norm_upper7 hy (show ‖(1:ℂ)‖=1 by simp) a
      rw [← d.direction i hy,show dot7 (d.v i) 1 = v.re by simp [dot7,v],mul_one] at hh
      change s≤r-a*v.re+a^2/(2*r) at hh
      have hd : a^2/(2*r)≤a^2 := (div_le_iff₀ (by linarith : 0<2*r)).2 (by
        have h := mul_nonneg (sq_nonneg a) (show 0≤2*r-1 by linarith)
        nlinarith only [h])
      linarith only [hh,hd]
    have hlo : r-a*v.re≤s := by
      have h := dot_self7 v
      rw [hv1,one_pow] at h
      have he : dot7 (d.y i-(a:ℂ)) v=r-a*v.re := by
        rw [d.root_direction i]
        change dot7 ((r:ℂ)*v-(a:ℂ)) v=_
        simp [dot7,Complex.mul_re,Complex.mul_im] at h ⊢
        first | linear_combination r*h | nlinarith only [h]
      have hh : dot7 (d.y i-(a:ℂ)) v ≤ ‖d.y i-(a:ℂ)‖ := by
        have ht := norm_sq_displaced7 (d.y i-(a:ℂ)) v (‖d.y i-(a:ℂ)‖)
        rw [hv1,one_pow,mul_one] at ht
        have hp := sq_nonneg ‖d.y i-(a:ℂ)-(‖d.y i-(a:ℂ)‖:ℂ)*v‖
        change 0<s at hs0
        change 0≤‖d.y i-(a:ℂ)-(s:ℂ)*v‖^2 at hp
        change ‖d.y i-(a:ℂ)-(s:ℂ)*v‖^2=s^2-2*s*dot7 (d.y i-(a:ℂ)) v+s^2 at ht
        by_contra! hbad
        change s < dot7 (d.y i-(a:ℂ)) v at hbad
        have hm := mul_pos hs0 (sub_pos.mpr hbad)
        nlinarith only [hp,ht,hm]
      rw [he] at hh
      exact hh
    have herror : |r-s-a*v.re| ≤a^2 := by rw [abs_le]; constructor <;> linarith only [hhi,hlo,sq_nonneg a]
    have he : (s:ℂ)*(u-v+(a:ℂ)*(1-v*(v.re:ℂ))) =
        ((r-s-a*v.re:ℝ):ℂ)*v+((a*(s-1):ℝ):ℂ)*(1-v*(v.re:ℂ)) := by
      push_cast
      linear_combination hys
    have h := norm_add_le (((r-s-a*v.re:ℝ):ℂ)*v) (((a*(s-1):ℝ):ℂ)*(1-v*(v.re:ℂ)))
    rw [← he,norm_mul,Complex.norm_of_nonneg hs0.le,norm_mul,Complex.norm_real,Real.norm_eq_abs,hv1,mul_one,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha0] at h
    have h2 := mul_le_mul_of_nonneg_left hunit (show 0≤a* |s-1| by positivity)
    have h3 := mul_le_mul_of_nonneg_right hs (norm_nonneg (u-v+(a:ℂ)*(1-v*(v.re:ℂ))))
    nlinarith only [h,herror,h2,h3, sq_nonneg (Real.sqrt s-1)]
  · have hs : s≤9/16 := by
      have h := (abs_le.mp hrad).1
      change a≤1/64 at ha
      linarith only [h,ha,lt_of_not_ge hr]
    have hl := small_radius_sqrt_loss14 s hs0.le hs
    have h := norm_add_le (u-v) ((a:ℂ)*(1-v*(v.re:ℂ)))
    rw [norm_mul,Complex.norm_of_nonneg ha0] at h
    have h' := norm_sub_le u v
    rw [hu] at h'
    have h2 := mul_le_mul_of_nonneg_left hunit ha0
    change a≤1/64 at ha
    nlinarith only [h,h',hv,h2,ha,hl,sq_nonneg a, mul_nonneg ha0 (abs_nonneg (s-1))]

-- Sum the first-order expansion, with uniform constants paying for all
-- exceptional small roots, including the possible zero roots of f.
theorem direction_shift_sum14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖∑ i, (d.u14 i.succ-d.v i+(d.a:ℂ)*(1-d.v i*((d.v i).re:ℂ)))‖≤500*((d.m:ℝ)+1)*d.a^2 := by
  have hs0 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.direction_shift_error14 ha i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs0
  have hp := (norm_sum_le _ _).trans hs0
  have hl := d.radial_L1_bound14 ha hscale
  rw [Fin.sum_univ_succ,d.r14_zero] at hl
  simp_rw [d.r14_succ] at hl
  norm_num at hl
  have hl' : (∑ i, |d.rootDist14 i-1|)≤6*((d.m:ℝ)+1)*d.a := by linarith only [hl]
  have h := mul_le_mul_of_nonneg_left hl' (show 0≤6*d.a by linarith [d.apos])
  have hs := d.sqrtLoss_bound14 ha
  unfold sqrtLoss14 scale14 at hs
  unfold scale14 at hscale
  have hN : 0≤(d.m:ℝ)*d.a^2 := by positivity
  nlinarith only [hp,h,hs,hscale,ha,sq_nonneg d.a,hN]

-- A unit direction at zero need not agree with the balanced direction v;
-- its non-unit contribution is paid for by the same radial loss.
theorem original_direction_defect14 (d : Counterexample12) (ha : d.a≤1/64) (i : Fin d.m) :
    1-‖d.v i‖^2≤16*(Real.sqrt (d.rootDist14 i)-1)^2 := by
  by_cases h : d.y i=0
  · have hs : d.rootDist14 i=d.a := by simp [rootDist14,h,abs_of_nonneg d.apos.le]
    rw [hs]
    have hh := small_radius_sqrt_loss14 d.a d.apos.le (ha.trans (by norm_num))
    nlinarith only [hh,sq_nonneg ‖d.v i‖]
  · rw [d.direction i h,unitDirection_norm7 h,one_pow,sub_self]
    positivity

-- Difference of squares on the closed unit disk.
theorem direction_square_diff14 (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) :
    ‖z^2-w^2‖≤2*‖z-w‖ := by
  rw [show z^2-w^2=(z-w)*(z+w) by ring,norm_mul]
  have h := (norm_add_le z w).trans (add_le_add hz hw)
  calc
    _≤‖z-w‖*2 := mul_le_mul_of_nonneg_left (by norm_num at h; exact h) (norm_nonneg _)
    _=_ := by ring

-- Original and translated angular moments differ by O(a), even if a
-- few original roots vanish.
theorem direction_L1_shift14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    (∑ i,‖d.u14 i.succ-d.v i‖)≤10*((d.m:ℝ)+1)*d.a := by
  have hp (i : Fin d.m) : ‖d.u14 i.succ-d.v i‖≤
      2*d.a+3*d.a^2+6*d.a* |d.rootDist14 i-1| +64*(Real.sqrt (d.rootDist14 i)-1)^2 := by
    let z := d.u14 i.succ-d.v i
    let w := (d.a:ℂ)*(1-d.v i*((d.v i).re:ℂ))
    have h := norm_sub_le (z+w) w
    rw [add_sub_cancel_right] at h
    have hw : ‖w‖≤2*d.a := by
      unfold w
      rw [norm_mul,Complex.norm_of_nonneg d.apos.le]
      have hbound : ‖1-d.v i*((d.v i).re:ℂ)‖≤2 := by
        have ht := norm_sub_le (1:ℂ) (d.v i*((d.v i).re:ℂ))
        rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at ht
        have h' := mul_le_mul (d.direction_norm i) ((Complex.abs_re_le_norm _).trans (d.direction_norm i)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
        linarith only [ht,h']
      simpa only [mul_comm d.a 2] using mul_le_mul_of_nonneg_left hbound d.apos.le
    have he := d.direction_shift_error14 ha i
    change ‖z+w‖≤_ at he
    change ‖z‖≤_
    linarith only [h,he,hw]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hl := d.radial_L1_bound14 ha hscale
  rw [Fin.sum_univ_succ,d.r14_zero] at hl
  simp_rw [d.r14_succ] at hl
  norm_num at hl
  have hl' : (∑ i,|d.rootDist14 i-1|)≤6*((d.m:ℝ)+1)*d.a := by linarith only [hl]
  have hh := mul_le_mul_of_nonneg_left hl' (show 0≤6*d.a by linarith [d.apos])
  have hs := d.sqrtLoss_bound14 ha
  unfold sqrtLoss14 scale14 at hs
  unfold scale14 at hscale
  have hN : (d.m:ℝ)*d.a^2≤((d.m:ℝ)+1)*d.a^2 := by nlinarith [sq_nonneg d.a]
  have hsmall : ((d.m:ℝ)+1)*d.a^2≤((d.m:ℝ)+1)*d.a/64 := by
    have h := mul_le_mul_of_nonneg_left ha (mul_nonneg (show 0≤(d.m:ℝ)+1 by positivity) d.apos.le)
    nlinarith only [h]
  nlinarith only [hsum,hh,hs,hscale,ha,hN,hsmall,d.apos.le, mul_nonneg d.mRpos.le d.apos.le]

end Counterexample12

namespace Counterexample12

theorem direction_square_transport14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖(∑ i,d.v i^2)-(∑ j,d.xi14 j^2)‖≤2+54*((d.m:ℝ)+1)*d.a := by
  let U : ℂ := ∑ i,d.u14 i^2
  let X : ℂ := ∑ j,d.xi14 j^2
  let V : ℂ := ∑ i,d.v i^2
  let c : ℝ := (d.m:ℝ)/((d.m:ℝ)+1)
  have hU : ‖U‖≤(d.m:ℝ)+1 := by
    unfold U
    apply (norm_sum_le _ _).trans
    simp only [norm_pow,show ∀ i : Fin (d.m+1), ‖d.u14 i‖=1 from fun _ => unit14_norm _,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] <;> rfl
  have he : (c:ℂ)*U-X=∑ j,∑ i,(d.p14.p j i:ℂ)*(d.u14 i^2-d.xi14 j^2) := by
    have h1 : (∑ j,∑ i,(d.p14.p j i:ℂ)*d.u14 i^2)=(c:ℂ)*U := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,← Complex.ofReal_sum,d.p14.col_sum,← Finset.mul_sum,c,U]
    have h2 : (∑ j,∑ i,(d.p14.p j i:ℂ)*d.xi14 j^2)=X := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,← Complex.ofReal_sum,d.p14.row_sum,Complex.ofReal_one,one_mul]
    rw [← h1,← h2,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hCX : ‖(c:ℂ)*U-X‖≤34*(d.m:ℝ)*d.a := by
    rw [he]
    apply (norm_sum_le _ _).trans
    have hs : (∑ j,‖∑ i,(d.p14.p j i:ℂ)*(d.u14 i^2-d.xi14 j^2)‖)≤2*(∑ j,∑ i,d.p14.p j i*d.angle14 j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      apply (norm_sum_le _ _).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_of_nonneg (d.p14.nonneg j i)]
      have h := mul_le_mul_of_nonneg_left (direction_square_diff14 (d.u14 i) (d.xi14 j) (le_of_eq (unit14_norm _)) (le_of_eq (unit14_norm _))) (d.p14.nonneg j i)
      change d.p14.p j i*‖d.u14 i^2-d.xi14 j^2‖≤d.p14.p j i*(2*d.angle14 j i) at h
      linarith only [h]
    exact hs.trans (by linarith only [d.angular_L1_bound14 ha hscale])
  have hC : 1-c=1/((d.m:ℝ)+1) := by unfold c; field_simp <;> ring
  have hC0 : 0≤1-c := by rw [hC]; positivity
  have hCU : ‖U-(c:ℂ)*U‖≤1 := by
    rw [show U-(c:ℂ)*U=(((1-c:ℝ):ℂ))*U by push_cast; ring,norm_mul,Complex.norm_of_nonneg hC0,hC]
    have h := mul_le_mul_of_nonneg_left hU (show 0≤1/((d.m:ℝ)+1) by positivity)
    have hpos : 0 < (d.m:ℝ)+1 := by positivity
    have he : (1/((d.m:ℝ)+1))*((d.m:ℝ)+1)=1 := div_mul_cancel₀ _ hpos.ne'
    rw [he] at h
    exact h
  have hVU : ‖V-U‖≤1+20*((d.m:ℝ)+1)*d.a := by
    have h := norm_sum_le (Finset.univ : Finset (Fin d.m)) (fun i => d.v i^2-d.u14 i.succ^2)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => direction_square_diff14 (d.v i) (d.u14 i.succ) (d.direction_norm i) (le_of_eq (unit14_norm _)))
    simp_rw [norm_sub_rev (d.v _)] at hs
    rw [← Finset.mul_sum] at hs
    have ht := d.direction_L1_shift14 ha hscale
    have he : V-U=(∑ i, (d.v i^2-d.u14 i.succ^2))-d.u14 0^2 := by
      unfold V U
      rw [Fin.sum_univ_succ,Finset.sum_sub_distrib]
      ring
    rw [he]
    have hh := norm_sub_le (∑ i, (d.v i^2-d.u14 i.succ^2)) (d.u14 0^2)
    rw [norm_pow,show ‖d.u14 0‖=1 from unit14_norm _,one_pow] at hh
    linarith only [h,hs,ht,hh]
  have h := norm_add_le (V-U) (U-X)
  rw [sub_add_sub_cancel] at h
  have hh := norm_add_le (U-(c:ℂ)*U) ((c:ℂ)*U-X)
  rw [sub_add_sub_cancel] at hh
  have hN : 0≤d.a := d.apos.le
  change ‖V-X‖≤_
  nlinarith only [h,hh,hVU,hCU,hCX,hN]

-- Reciprocal radii can be replaced by unit directions at O(a²) cost.
theorem inverse_direction_error14 (d : Counterexample12) (ha : d.a≤1/64) (j : Fin d.m) :
    ‖(d.c14 j)⁻¹-star (d.xi14 j)‖≤4* |d.s14 j-1| := by
  let c := d.c14 j
  let s := d.s14 j
  let u := d.xi14 j
  have hs : 3/4≤s := d.crit_radius14 ha j
  have hs0 : 0<s := by linarith
  have hne : c≠0 := norm_pos_iff.mp hs0
  have h1 : ‖c⁻¹-star c‖≤3* |s-1| := by
    rw [inverse_conjugate_error12 _ hne]
    change |s⁻¹-s| ≤_
    rw [show s⁻¹-s=(1-s)*(1+s⁻¹) by field_simp [hs0.ne'] <;> ring,abs_mul,abs_sub_comm 1 s,abs_of_nonneg (show 0≤1+s⁻¹ by positivity)]
    have hi : s⁻¹≤2 := by
      rw [← one_div]
      exact (div_le_iff₀ hs0).2 (by linarith : (1:ℝ)≤2*s)
    calc
      _≤ |s-1| *3 := mul_le_mul_of_nonneg_left (by linarith only [hi]) (abs_nonneg _)
      _=_ := by ring
  have h2 : ‖star c-star u‖= |s-1| := by
    rw [← star_sub,norm_star]
    have he : c-u=((s-1:ℝ):ℂ)*u := by
      have hc : (s:ℂ)*u=c := unit14_scale _
      rw [← hc,Complex.ofReal_sub,Complex.ofReal_one]; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖u‖=1 from unit14_norm _,mul_one]
  have h := norm_add_le (c⁻¹-star c) (star c-star u)
  rw [sub_add_sub_cancel] at h
  change ‖c⁻¹-star u‖≤_
  linarith only [h,h1,h2]

theorem inverse_square_moment14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖(∑ i,d.v i^2)‖≤((d.m:ℝ)+1)*‖d.Llinear14‖+2+54*((d.m:ℝ)+1)*d.a+72*d.scale14 := by
  let X : ℂ := ∑ j,d.xi14 j^2
  let Y : ℂ := ∑ j,((d.c14 j)⁻¹)^2
  have hp (j : Fin d.m) : ‖((d.c14 j)⁻¹)^2-(star (d.xi14 j))^2‖≤12* |d.s14 j-1| := by
    have hs := d.crit_radius14 ha j
    have hq : ‖(d.c14 j)⁻¹‖≤2 := by
      rw [norm_inv,inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0<‖d.c14 j‖)).2 (by linarith)
    have hu : ‖star (d.xi14 j)‖=1 := by rw [norm_star]; exact unit14_norm _
    rw [show ((d.c14 j)⁻¹)^2-(star (d.xi14 j))^2=((d.c14 j)⁻¹-star (d.xi14 j))*((d.c14 j)⁻¹+star (d.xi14 j)) by ring,norm_mul]
    have hsum := (norm_add_le ((d.c14 j)⁻¹) (star (d.xi14 j))).trans (add_le_add hq hu.le)
    have hsum' : ‖(d.c14 j)⁻¹+star (d.xi14 j)‖≤3 := by linarith only [hsum]
    have h := mul_le_mul (d.inverse_direction_error14 ha j) hsum' (norm_nonneg _) (by positivity : 0≤4* |d.s14 j-1|)
    linarith only [h]
  have hYX : ‖Y-star X‖≤72*d.scale14 := by
    have he : Y-star X=∑ j, (((d.c14 j)⁻¹)^2-(star (d.xi14 j))^2) := by
      unfold Y X
      simp only [star_sum,star_pow,Finset.sum_sub_distrib]
    rw [he]
    apply (norm_sum_le _ _).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    rw [← Finset.mul_sum] at h
    have hn : 0≤∑ j,d.delta14 j := Finset.sum_nonneg (fun j _ => d.delta_nonneg14 j)
    linarith only [h,hn,d.critical_radial_bounds14 ha hscale]
  have hY : ‖Y‖=((d.m:ℝ)+1)*‖d.Llinear14‖ := by
    have he : Y=-((d.m:ℂ)+1)*d.Llinear14 := by unfold Y Llinear14; field_simp [degree_complex_ne_zero d.m] <;> ring
    rw [he,norm_mul,norm_neg,show ‖(d.m:ℂ)+1‖=(d.m:ℝ)+1 from by simpa using degree_norm d.m (1:ℂ)]
  have h := norm_sub_le Y (Y-star X)
  rw [show Y-(Y-star X)=star X by ring,norm_star] at h
  have ht := norm_add_le ((∑ i,d.v i^2)-X) X
  rw [sub_add_cancel] at ht
  have hV := d.direction_square_transport14 ha hscale
  change ‖(∑ i,d.v i^2)-X‖≤_ at hV
  linarith only [h,hY,hYX,ht,hV]

end Counterexample12

-- The exact complex form of the first-order angular displacement.
theorem direction_re_identity14 (z : ℂ) :
    1-z*(z.re:ℂ)=(1-z^2)/2+(((1-‖z‖^2:ℝ):ℂ))/2 := by
  have he : (2:ℂ)*(1-z*(z.re:ℂ))=(1-z^2)+((1-‖z‖^2:ℝ):ℂ) := by
    have hs : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [hs]
  linear_combination he/2

namespace Counterexample12

theorem direction_first_moment14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖(∑ i,d.u14 i)+(((d.m:ℂ)+1)*(d.a:ℂ))/2‖≤
      4+600*((d.m:ℝ)+1)*d.a^2+((d.m:ℝ)+1)*d.a*‖d.Llinear14‖/2 := by
  let N : ℝ := (d.m:ℝ)+1
  let V : ℂ := ∑ i,d.v i^2
  let T : ℂ := ∑ i,d.v i
  let U : ℂ := ∑ i,d.u14 i
  let H : ℝ := ∑ i, (1-‖d.v i‖^2)
  let E : ℂ := ∑ i, (d.u14 i.succ-d.v i+(d.a:ℂ)*(1-d.v i*((d.v i).re:ℂ)))
  have hH0 : 0≤H := by
    apply Finset.sum_nonneg
    intro i _
    have h := mul_nonneg (sub_nonneg.mpr (d.direction_norm i)) (show 0≤1+‖d.v i‖ by positivity)
    nlinarith only [h]
  have hH : H≤66*d.scale14 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.original_direction_defect14 ha i)
    rw [← Finset.mul_sum] at h
    change H≤16*d.sqrtLoss14 at h
    linarith only [h,d.sqrtLoss_bound14 ha,hscale,ha]
  have hE : ‖E‖≤500*N*d.a^2 := d.direction_shift_sum14 ha hscale
  have hU0 : d.u14 0=1 := by simp [u14,unit14,d.z14_zero]
  have he : U+(N:ℂ)*(d.a:ℂ)/2 = E+T+(1:ℂ)+(d.a:ℂ)/2+(d.a:ℂ)*V/2-(d.a:ℂ)*(H:ℂ)/2 := by
    have h1 : (∑ i : Fin d.m,d.u14 i.succ)=U-1 := by unfold U; rw [Fin.sum_univ_succ,hU0]; ring
    have h2 : (∑ i, (d.a:ℂ)*(1-d.v i*((d.v i).re:ℂ)))=(d.a:ℂ)*((d.m:ℂ)-V)/2+(d.a:ℂ)*(H:ℂ)/2 := by
      have hvsum : (∑ i : Fin d.m, (1-d.v i^2 : ℂ)) = (d.m:ℂ)-V := by
        simp only [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hhsum : (∑ i : Fin d.m, ((1-‖d.v i‖^2:ℝ):ℂ)) = (H:ℂ) := by
        simp only [← Complex.ofReal_sum, H]
      calc
        _ = ∑ i : Fin d.m, ((d.a:ℂ)*(1-d.v i^2)/2+
            (d.a:ℂ)*((1-‖d.v i‖^2:ℝ):ℂ)/2) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [direction_re_identity14]
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            hvsum, hhsum]
    unfold E
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h1,h2]
    dsimp [N]
    push_cast
    ring
  have hV : ‖V‖≤N*‖d.Llinear14‖+2+54*N*d.a+72*d.scale14 := d.inverse_square_moment14 ha hscale
  have hT : ‖T‖≤1 := d.direction_sum
  have hN0 : 0<N := by dsimp [N]; positivity
  have hS : d.scale14≤N*d.a^2 := by unfold scale14 N; nlinarith [sq_nonneg d.a]
  have hA : d.a*d.scale14≤N*d.a^2/64 := by
    have h := mul_le_mul_of_nonneg_left ha d.scale_nonneg14
    linarith only [h,hS]
  have hh := norm_add_le E T
  have h1 := norm_add_le (E+T) (1:ℂ)
  have h2 := norm_add_le (E+T+1) ((d.a:ℂ)/2)
  have h3 := norm_add_le (E+T+1+(d.a:ℂ)/2) ((d.a:ℂ)*V/2)
  have h4 := norm_sub_le (E+T+1+(d.a:ℂ)/2+(d.a:ℂ)*V/2) ((d.a:ℂ)*(H:ℂ)/2)
  rw [← he] at h4
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  simp only [norm_one,norm_div,norm_mul,Complex.norm_of_nonneg d.apos.le,Complex.norm_of_nonneg hH0,htwo] at h1 h2 h3 h4
  have hm1 := mul_le_mul_of_nonneg_left hV (div_nonneg d.apos.le (by norm_num : (0:ℝ)≤2))
  have hm2 := mul_le_mul_of_nonneg_left hH (div_nonneg d.apos.le (by norm_num : (0:ℝ)≤2))
  change ‖U+((d.m:ℂ)+1)*(d.a:ℂ)/2‖≤_
  have hcast : (N:ℂ)=(d.m:ℂ)+1 := by dsimp [N]; push_cast <;> rfl
  rw [hcast] at h4
  nlinarith only [hh,h1,h2,h3,h4,hE,hT,hm1,hm2,hA,hS,ha, d.apos.le]

theorem translated_centroid_error14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖(∑ j,d.c14 j)-(∑ i,d.u14 i)‖≤1+170*((d.m:ℝ)+1)*d.a^2 := by
  let N : ℝ := (d.m:ℝ)+1
  let c : ℝ := (d.m:ℝ)/N
  let U : ℂ := ∑ i,d.u14 i
  let Z : ℂ := ∑ i,d.z14 i
  let C : ℂ := ∑ j,d.c14 j
  have hc : 0≤c := by unfold c N; positivity
  have hc1 : c≤1 := (div_le_iff₀ (by unfold N; positivity)).2 (by unfold N; linarith)
  have hC : C=(c:ℂ)*Z := by
    unfold C Z
    simp_rw [d.p14.barycentre]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← Complex.ofReal_sum,d.p14.col_sum,← Finset.mul_sum,c,N]
  have hZ : ‖Z-U‖≤170*N*d.a^2 := by
    have he : Z-U=∑ i, ((d.r14 i-1:ℝ):ℂ)*d.u14 i := by
      unfold Z U
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h : (d.r14 i:ℂ)*d.u14 i=d.z14 i := unit14_scale _
      rw [← h,Complex.ofReal_sub,Complex.ofReal_one]; ring
    rw [he]; exact d.radial_coupling14 ha hscale
  have hU : ‖U‖≤N := by
    apply (norm_sum_le _ _).trans
    simp only [show ∀ i : Fin (d.m+1), ‖d.u14 i‖=1 from fun _ => unit14_norm _,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one,N] <;> rfl
  have h1 : ‖(c:ℂ)*(Z-U)‖≤170*N*d.a^2 := by
    rw [norm_mul,Complex.norm_of_nonneg hc]
    calc
      _≤1*‖Z-U‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _≤_ := by simpa using hZ
  have h2 : ‖((c-1:ℝ):ℂ)*U‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc1)]
    have he : -(c-1)=1/N := by unfold c N; field_simp <;> ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hU (show 0≤1/N by unfold N; positivity)
    have hNpos : 0<N := by unfold N; positivity
    have he' : (1/N)*N=1 := div_mul_cancel₀ _ hNpos.ne'
    rw [he'] at h
    exact h
  have hh := norm_add_le ((c:ℂ)*(Z-U)) (((c-1:ℝ):ℂ)*U)
  have he : (c:ℂ)*(Z-U)+((c-1:ℝ):ℂ)*U=C-U := by rw [hC,Complex.ofReal_sub,Complex.ofReal_one]; ring
  rw [he] at hh
  change ‖C-U‖≤_
  linarith only [hh,h1,h2]

theorem L_zero_first_error14 (d : Counterexample12) (ha : d.a≤1/64) (hscale : 1≤d.scale14) :
    ‖d.L14 0-(d.a:ℂ)/2‖≤5/((d.m:ℝ)+1)+800*d.a^2+d.a*‖d.Llinear14‖/2 := by
  let N : ℝ := (d.m:ℝ)+1
  let U : ℂ := ∑ i,d.u14 i
  let C : ℂ := ∑ j,d.c14 j
  let Y : ℂ := ∑ j,(d.c14 j)⁻¹
  have hN : 0<N := by unfold N; positivity
  have hNC : (N:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hscaleN : d.scale14≤N*d.a^2 := by unfold scale14 N; nlinarith [sq_nonneg d.a]
  have hY : ‖Y-star C‖≤18*d.scale14 := by
    have he : Y-star C=∑ j,((d.c14 j)⁻¹-star (d.c14 j)) := by unfold Y C; simp only [Finset.sum_sub_distrib,star_sum]
    rw [he]
    apply (norm_sum_le _ _).trans
    have hp (j : Fin d.m) : ‖(d.c14 j)⁻¹-star (d.c14 j)‖≤3* |d.s14 j-1| := by
      let s := d.s14 j
      have hs : 3/4≤s := d.crit_radius14 ha j
      have hs0 : 0<s := by linarith
      rw [inverse_conjugate_error12 _ (norm_pos_iff.mp hs0)]
      change |s⁻¹-s| ≤_
      rw [show s⁻¹-s=(1-s)*(1+s⁻¹) by field_simp [hs0.ne'] <;> ring,abs_mul,abs_sub_comm 1 s,abs_of_nonneg (show 0≤1+s⁻¹ by positivity)]
      have hi : s⁻¹≤2 := by
        rw [← one_div]
        exact (div_le_iff₀ hs0).2 (by linarith : (1:ℝ)≤2*s)
      calc
        _≤ |s-1| *3 := mul_le_mul_of_nonneg_left (by linarith only [hi]) (abs_nonneg _)
        _=_ := by ring
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    rw [← Finset.mul_sum] at h
    have hn : 0≤∑ j,d.delta14 j := Finset.sum_nonneg (fun j _ => d.delta_nonneg14 j)
    linarith only [h,hn,d.critical_radial_bounds14 ha hscale]
  have hC := d.translated_centroid_error14 ha hscale
  change ‖C-U‖≤_ at hC
  have hU := d.direction_first_moment14 ha hscale
  change ‖U+((d.m:ℂ)+1)*(d.a:ℂ)/2‖≤_ at hU
  have hcast : (N:ℂ)=(d.m:ℂ)+1 := by unfold N; push_cast <;> rfl
  rw [← hcast] at hU
  have hstar : ‖star U+(N:ℂ)*(d.a:ℂ)/2‖=‖U+(N:ℂ)*(d.a:ℂ)/2‖ := by
    rw [← norm_star (U+(N:ℂ)*(d.a:ℂ)/2)]
    simp [star_add,star_mul,star_div₀,Complex.star_def] <;> congr 1 <;> ring
  have hstarC : ‖star C-star U‖=‖C-U‖ := by rw [← star_sub,norm_star]
  have ht := norm_add_le (Y-star C) (star C-star U)
  rw [sub_add_sub_cancel,hstarC] at ht
  have h := norm_add_le (Y-star U) (star U+(N:ℂ)*(d.a:ℂ)/2)
  rw [show Y-star U+(star U+(N:ℂ)*(d.a:ℂ)/2)=Y+(N:ℂ)*(d.a:ℂ)/2 by ring,hstar] at h
  have hL : (N:ℂ)*(d.L14 0-(d.a:ℂ)/2)=-(Y+(N:ℂ)*(d.a:ℂ)/2) := by
    unfold L14 Y
    simp only [zero_sub,inv_neg,Finset.sum_neg_distrib]
    rw [← hcast]
    field_simp [hNC] <;> ring
  have hnorm := congrArg norm hL
  rw [norm_mul,Complex.norm_of_nonneg hN.le,norm_neg] at hnorm
  suffices hmul : N*‖d.L14 0-(d.a:ℂ)/2‖ ≤ N*(5/N+800*d.a^2+d.a*‖d.Llinear14‖/2) by
    by_contra! hh
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hh hN)
  rw [hnorm]
  change _≤N*(5/N+800*d.a^2+d.a*‖d.Llinear14‖/2)
  have hEq : N*(5/N+800*d.a^2+d.a*‖d.Llinear14‖/2)=5+800*N*d.a^2+N*d.a*‖d.Llinear14‖/2 := by field_simp [hN.ne'] <;> ring
  rw [hEq]
  linarith only [h,ht,hY,hC,hU,hscaleN,show 0≤N*d.a^2 by positivity]

-- The exact first-order limit needed for the last, local analytic step.
theorem L_zero_scaled_limit14 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (ha : Tendsto (fun n => (d n).a) atTop (𝓝 0)) :
    Tendsto (fun n => (d n).L14 0 / ((d n).a:ℂ)) atTop (𝓝 ((1:ℂ)/2)) := by
  have hs := small_scale_diverges14 d hm ha
  have hl := Llinear_limit14 d hm ha
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h1 : Filter.Eventually (fun n : ℕ => (d n).a < min (1/64) (ε/3200)) atTop := ha.eventually (eventually_lt_nhds (lt_min (by norm_num) (by positivity)))
  have h2 : Filter.Eventually (fun n : ℕ => max 1 (20/ε)<(d n).scale14) atTop := hs.eventually (eventually_gt_atTop _)
  have h3 : Filter.Eventually (fun n : ℕ => ‖(d n).Llinear14‖<ε/2) atTop := by
    have h := Metric.tendsto_nhds.1 hl (ε/2) (by positivity)
    simpa only [dist_zero_right] using h
  filter_upwards [h1,h2,h3] with n hn hs' hl'
  let z := d n
  let N : ℝ := (z.m:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have hz : z.a≤1/64 := hn.le.trans (min_le_left _ _)
  have hz' : z.a<ε/3200 := hn.trans_le (min_le_right _ _)
  have hsc : 1≤z.scale14 := (le_max_left _ _).trans hs'.le
  have hsc' : 20/ε<z.scale14 := (le_max_right _ _).trans_lt hs'
  have hErr := z.L_zero_first_error14 hz hsc
  have h5 : z.scale14≤N*z.a := by
    have h := mul_le_mul_of_nonneg_left (show z.a≤1 by linarith) (mul_nonneg z.mRpos.le z.apos.le)
    unfold scale14 N
    nlinarith only [h,z.apos.le]
  have h6 : 5/(N*z.a)<ε/4 := by
    apply (div_lt_iff₀ (mul_pos hN z.apos)).2
    have h := (div_lt_iff₀ hε).1 hsc'
    have h' := mul_le_mul_of_nonneg_right h5 hε.le
    nlinarith only [h,h']
  change dist (z.L14 0/(z.a:ℂ)) ((1:ℂ)/2)<ε
  rw [dist_eq_norm,show z.L14 0/(z.a:ℂ)-(1:ℂ)/2=(z.L14 0-(z.a:ℂ)/2)/(z.a:ℂ) by field_simp [Complex.ofReal_ne_zero.mpr z.apos.ne'] <;> ring,norm_div,Complex.norm_of_nonneg z.apos.le]
  apply (div_lt_iff₀ z.apos).2
  have hh := (div_lt_iff₀ (mul_pos hN z.apos)).1 h6
  have hD : 5/N<ε*z.a/4 := (div_lt_iff₀ hN).2 (by nlinarith only [hh])
  have hza := mul_lt_mul_of_pos_right hz' z.apos
  have hla := mul_lt_mul_of_pos_left hl' z.apos
  change ‖z.L14 0-(z.a:ℂ)/2‖≤5/N+800*z.a^2+z.a*‖z.Llinear14‖/2 at hErr
  linarith only [hErr,hD,hza,hla,mul_pos hε z.apos]

end Counterexample12


/-! Local analytic zero counting, via a quantitative inverse and a contraction
    around each positive imaginary period of the exponential. -/

-- A quantitative zero criterion on a closed complex disk.  This uses the
-- contraction mapping theorem in mathlib; it does not assume Rouché.
theorem contraction_zero14 (f D : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0<R)
    (hd : ∀ z ∈ Metric.closedBall c R, HasDerivAt f (D z) z)
    (hD : ∀ z ∈ Metric.closedBall c R, ‖1-D z‖≤1/2)
    (hc : ‖f c‖≤R/2) : ∃ z ∈ Metric.closedBall c R, f z=0 := by
  let S := Metric.closedBall c R
  let T : ℂ → ℂ := fun z => z-f z
  have hmem : c∈S := Metric.mem_closedBall_self hR.le
  have hLip (z w : ℂ) (hz : z∈S) (hw : w∈S) : ‖T z-T w‖≤(1/2:ℝ)*‖z-w‖ := by
    have hder : ∀ x∈S, HasDerivWithinAt T (1-D x) S x := fun x hx =>
      ((hasDerivAt_id' x).sub (hd x hx)).hasDerivWithinAt
    exact (convex_closedBall c R).norm_image_sub_le_of_norm_hasDerivWithin_le hder hD hw hz
  have hmap (z : ℂ) (hz : z∈S) : T z∈S := by
    have h := norm_add_le (T z-T c) (T c-c)
    rw [sub_add_sub_cancel] at h
    have htc : T c-c=-f c := by unfold T; ring
    rw [htc,norm_neg] at h
    have hz' : ‖z-c‖≤R := by simpa only [S,Metric.mem_closedBall,dist_eq_norm] using hz
    have hh := hLip z c hz hmem
    change dist (T z) c≤R
    rw [dist_eq_norm]
    linarith only [h,hh,hz',hc]
  let T' : S → S := fun z => ⟨T z, hmap z z.property⟩
  letI : CompleteSpace S := (show IsClosed S from Metric.isClosed_closedBall).isComplete.completeSpace_coe
  let K : NNReal := ⟨1/2,by norm_num⟩
  have hK : ContractingWith K T' := by
    constructor
    · change (1/2:NNReal)<1; norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro z w
      change dist (T (z:ℂ)) (T (w:ℂ))≤(1/2:ℝ)*dist (z:ℂ) (w:ℂ)
      simpa only [dist_eq_norm] using hLip z w z.property w.property
  letI : Nonempty S := ⟨⟨c,hmem⟩⟩
  let z := hK.fixedPoint
  have hf : T' z=z := hK.fixedPoint_isFixedPt
  have hh := congrArg Subtype.val hf
  change (z:ℂ)-f (z:ℂ)=(z:ℂ) at hh
  refine ⟨z,z.property,?_⟩
  linear_combination -hh

-- The elementary inverse theorem in a form uniform on a whole disk.
theorem near_identity_inverse14 (F D : ℂ → ℂ)
    (h0 : F 0=0) (hd : ∀ z : ℂ, ‖z‖≤1 → HasDerivAt F (D z) z)
    (hD : ∀ z : ℂ, ‖z‖≤1 → ‖D z-1‖≤1/100) :
    ∃ g : ℂ → ℂ, g 0=0 ∧
      (∀ v : ℂ, ‖v‖≤1/2 → ‖g v‖≤1 ∧ F (g v)=v) ∧
      (∀ v : ℂ, ‖v‖<1/2 → HasDerivAt g (D (g v))⁻¹ v) := by
  classical
  let S := Metric.closedBall (0:ℂ) 1
  have hS (z : ℂ) : z∈S ↔ ‖z‖≤1 := by simp [S,Metric.mem_closedBall,dist_zero_right]
  have hR (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) :
      ‖F z-z-(F w-w)‖≤(1/100:ℝ)*‖z-w‖ := by
    have hder : ∀ x∈S, HasDerivWithinAt (fun y => F y-y) (D x-1) S x :=
      fun x hx => ((hd x ((hS x).1 hx)).sub (hasDerivAt_id' x)).hasDerivWithinAt
    have hb : ∀ x∈S, ‖D x-1‖≤1/100 := fun x hx => hD x ((hS x).1 hx)
    exact (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb ((hS w).2 hw) ((hS z).2 hz)
  have hlow (z w : ℂ) (hz : ‖z‖≤1) (hw : ‖w‖≤1) : ‖z-w‖≤2*‖F z-F w‖ := by
    have h := norm_sub_le (F z-F w) (F z-z-(F w-w))
    rw [show F z-F w-(F z-z-(F w-w))=z-w by ring] at h
    have hh := hR z w hz hw
    linarith only [h,hh,norm_nonneg (z-w)]
  have hex (v : ℂ) (hv : ‖v‖≤1/2) : ∃ z : ℂ, ‖z‖≤1 ∧ F z=v := by
    obtain ⟨z,hz,he⟩ := contraction_zero14 (fun z => F z-v) D 0 1 (by norm_num)
      (fun z hz => (hd z ((hS z).1 hz)).sub_const v)
      (fun z hz => by rw [norm_sub_rev]; exact (hD z ((hS z).1 hz)).trans (by norm_num))
      (by simpa only [h0,zero_sub,norm_neg] using hv)
    exact ⟨z,(hS z).1 hz,sub_eq_zero.mp he⟩
  let g : ℂ → ℂ := fun v => if hv : ‖v‖≤1/2 then Classical.choose (hex v hv) else 0
  have hg (v : ℂ) (hv : ‖v‖≤1/2) : ‖g v‖≤1 ∧ F (g v)=v := by
    dsimp [g]; rw [dif_pos hv]; exact Classical.choose_spec (hex v hv)
  have hg0 : g 0=0 := by
    have hh := hg 0 (by norm_num)
    have h := hlow (g 0) 0 hh.1 (by norm_num)
    rw [hh.2,h0,sub_self,norm_zero,mul_zero,sub_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  refine ⟨g,hg0,hg,?_⟩
  intro v hv
  have hv' : ‖v‖≤1/2 := hv.le
  have hgv := hg v hv'
  have hDne : D (g v)≠0 := by
    intro h
    have hh := hD (g v) hgv.1
    rw [h,zero_sub,norm_neg,norm_one] at hh
    norm_num at hh
  have hball : ∀ᶠ w : ℂ in 𝓝 v, ‖w‖≤1/2 :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds hv)).mono (fun _ h => h.le)
  have hcont : ContinuousAt g v := by
    apply Metric.continuousAt_iff.2
    intro ε hε
    let δ := min (ε/2) (1/2-‖v‖)
    have hδ : 0<δ := lt_min (by positivity) (by linarith)
    refine ⟨δ,hδ,?_⟩
    intro w hw
    have hw' : ‖w-v‖<δ := by simpa only [dist_eq_norm] using hw
    have hwball : ‖w‖≤1/2 := by
      have h := norm_add_le (w-v) v
      rw [sub_add_cancel] at h
      have hh := hw'.trans_le (min_le_right _ _)
      linarith only [h,hh]
    have hgw := hg w hwball
    have hh := hlow (g w) (g v) hgw.1 hgv.1
    rw [hgw.2,hgv.2] at hh
    rw [dist_eq_norm]
    have h := hw'.trans_le (min_le_left _ _)
    linarith only [hh,h]
  exact HasDerivAt.of_local_left_inverse hcont (hd _ hgv.1) hDne
    (hball.mono (fun w hw => (hg w hw).2))

-- Small exponential increments, used only in disks of fixed radius 1/8.
theorem exp_increment14 (z : ℂ) (hz : ‖z‖≤1/8) : ‖Complex.exp z-1‖≤1/4 := by
  have h := exp_centered_error12 z 0 ‖z‖ 0 le_rfl (by simp)
  simp only [add_zero,zero_add] at h
  have he : Real.exp ‖z‖≤2 := by
    have h1 := Real.exp_le_exp.mpr hz
    have h2 : Real.exp (1/8:ℝ)≤2 := by
      have h := Real.add_one_le_exp (-(1/8:ℝ))
      rw [Real.exp_neg] at h
      have hp := Real.exp_pos (1/8:ℝ)
      have hh := (le_div_iff₀ hp).1 (show (7/8:ℝ)≤1/Real.exp (1/8:ℝ) by rw [one_div]; linarith only [h])
      linarith only [hh]
    exact h1.trans h2
  have ht := norm_add_le (Complex.exp z-(1+z)) z
  rw [show Complex.exp z-(1+z)+z=Complex.exp z-1 by ring] at ht
  have hprod := mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖)
  have hsq := mul_le_mul_of_nonneg_right hz (norm_nonneg z)
  nlinarith only [h,ht,hprod,hsq,hz]

-- Normalized analytic model: derivative p'(z)=exp(K F(z)), F is close
-- to the identity and F'' is uniformly bounded.  We construct a single
-- zero near each imaginary period of exp; the zeros will be distinct.
theorem local_period_zeros14 (p F D E : ℂ → ℂ) (K : ℂ)
    (hK : 1≤‖K‖) (hp0 : p 0=0) (hF0 : F 0=0) (hD0 : D 0=1)
    (hp : ∀ z : ℂ, ‖z‖≤1 → HasDerivAt p (Complex.exp (K*F z)) z)
    (hF : ∀ z : ℂ, ‖z‖≤1 → HasDerivAt F (D z) z)
    (hD : ∀ z : ℂ, ‖z‖≤1 → ‖D z-1‖≤1/100)
    (hE : ∀ z : ℂ, ‖z‖≤1 → HasDerivAt D (E z) z)
    (hEb : ∀ z : ℂ, ‖z‖≤1 → ‖E z‖≤16) :
    ∀ c : ℂ, c.re=0 → Complex.exp c=1 → ‖c‖≤‖K‖/32768 →
       1/8<‖c‖ → 1≤‖K‖/4 →
       ∃ z : ℂ, ‖z‖≤1 ∧ p z=0 ∧ ‖K*F z-c‖≤1/8 := by
  obtain ⟨g,hg0,hg,hgd⟩ := near_identity_inverse14 F D hF0 hF hD
  have hKp : 0<‖K‖ := by linarith
  have hKn : K≠0 := norm_pos_iff.mp hKp
  let ψ : ℂ → ℂ := fun s => g (s/K)
  let A : ℂ → ℂ := fun s => (D (ψ s))⁻¹
  let P : ℂ → ℂ := fun s => K*p (ψ s)
  let B : ℂ → ℂ := fun s => P s-Complex.exp s*A s
  have hψ0 : ψ 0=0 := by simp [ψ,hg0]
  have hA0 : A 0=1 := by simp [A,hψ0,hD0]
  have hP0 : P 0=0 := by simp [P,hψ0,hp0]
  have hB0 : B 0=-1 := by simp [B,hA0,hP0]
  have hψ (s : ℂ) (hs : ‖s‖<‖K‖/2) : ‖ψ s‖≤1 ∧ K*F (ψ s)=s := by
    have hh : ‖s/K‖≤1/2 := by rw [norm_div]; exact (div_le_iff₀ hKp).2 (by linarith only [hs])
    have hh' := hg (s/K) hh
    refine ⟨hh'.1,?_⟩
    unfold ψ
    rw [hh'.2]
    field_simp [hKn]
  have hDlow (s : ℂ) (hs : ‖s‖<‖K‖/2) : 1/2≤‖D (ψ s)‖ := by
    have hh := hD _ (hψ s hs).1
    have h := norm_sub_le (D (ψ s)) (D (ψ s)-1)
    rw [show D (ψ s)-(D (ψ s)-1)=1 by ring,norm_one] at h
    linarith only [hh,h]
  have hDne (s : ℂ) (hs : ‖s‖<‖K‖/2) : D (ψ s)≠0 := norm_pos_iff.mp (by linarith only [hDlow s hs])
  have hψd (s : ℂ) (hs : ‖s‖<‖K‖/2) : HasDerivAt ψ ((D (ψ s))⁻¹/K) s := by
    have hh : ‖s/K‖<1/2 := by rw [norm_div]; exact (div_lt_iff₀ hKp).2 (by linarith only [hs])
    have ht := (hgd (s/K) hh).comp s ((hasDerivAt_id' s).div_const K)
    simpa only [Function.comp_def,ψ,div_eq_mul_inv,one_mul] using ht
  have hAb (s : ℂ) (hs : ‖s‖<‖K‖/2) : ‖A s-1‖≤1/50 := by
    have hh := hD _ (hψ s hs).1
    unfold A
    rw [show (D (ψ s))⁻¹-1=(1-D (ψ s))/D (ψ s) by field_simp [hDne s hs] <;> ring,norm_div,norm_sub_rev]
    exact (div_le_iff₀ (norm_pos_iff.mpr (hDne s hs))).2 (by linarith only [hh,hDlow s hs])
  let A' : ℂ → ℂ := fun s => -E (ψ s)/(K*(D (ψ s))^3)
  have hAd (s : ℂ) (hs : ‖s‖<‖K‖/2) : HasDerivAt A (A' s) s := by
    have hh := (hE _ (hψ s hs).1).comp s (hψd s hs)
    have hi := hh.inv (hDne s hs)
    convert hi using 1 <;> (dsimp [A,A',Function.comp_def]; field_simp [hKn,hDne s hs] <;> ring)
  have hAdb (s : ℂ) (hs : ‖s‖<‖K‖/2) : ‖A' s‖≤128/‖K‖ := by
    unfold A'
    rw [norm_div,norm_neg,norm_mul,norm_pow]
    have ht : (1/2:ℝ)^3≤‖D (ψ s)‖^3 := pow_le_pow_left₀ (by norm_num) (hDlow s hs) _
    have hh : ‖E (ψ s)‖≤16 := hEb _ (hψ s hs).1
    have hDpos : 0<‖D (ψ s)‖ := by linarith only [hDlow s hs]
    apply (div_le_iff₀ (mul_pos hKp (pow_pos hDpos 3))).2
    have he : 128/‖K‖*(‖K‖*‖D (ψ s)‖^3)=128*‖D (ψ s)‖^3 := by field_simp [hKp.ne'] <;> ring
    rw [he]
    linarith only [ht,hh]
  have hPd (s : ℂ) (hs : ‖s‖<‖K‖/2) : HasDerivAt P (Complex.exp s*A s) s := by
    have hh := ((hp _ (hψ s hs).1).comp s (hψd s hs)).const_mul K
    have he := (hψ s hs).2
    convert hh using 1 <;> (first | rfl | (dsimp [P,A,Function.comp_def]; rw [he]; field_simp [hKn,hDne s hs] <;> ring))
  have hBd (s : ℂ) (hs : ‖s‖<‖K‖/2) : HasDerivAt B (-Complex.exp s*A' s) s := by
    have hh := (hPd s hs).sub ((Complex.hasDerivAt_exp s).mul (hAd s hs))
    convert hh using 1 <;> (dsimp [B]; ring)
  intro c hcre hce hcb hcn hKbig
  have hcnorm : ‖c‖<‖K‖/2 := by linarith only [hcb,hKp]
  -- Integrate B' along the imaginary segment: exp has norm exactly one.
  let b : ℝ → ℂ := fun x => B ((x:ℂ)*c)
  have hb (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : HasDerivWithinAt b (-Complex.exp ((x:ℂ)*c)*A' ((x:ℂ)*c)*c) (Icc 0 1) x := by
    have h : ‖(x:ℂ)*c‖≤‖c‖ := by
      rw [norm_mul,Complex.norm_of_nonneg hx.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 (norm_nonneg c)
    have hd := (hBd ((x:ℂ)*c) (h.trans_lt hcnorm)).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).mul_const c)
    have hbder : HasDerivAt b (-Complex.exp ((x:ℂ)*c)*A' ((x:ℂ)*c)*c) x := by
      simpa only [b,Function.comp_def,one_mul] using hd.comp_ofReal
    exact hbder.hasDerivWithinAt
  have hbb (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ‖-Complex.exp ((x:ℂ)*c)*A' ((x:ℂ)*c)*c‖≤128/‖K‖*‖c‖ := by
    have h : ‖(x:ℂ)*c‖≤‖c‖ := by rw [norm_mul,Complex.norm_of_nonneg hx.1]; simpa using mul_le_mul_of_nonneg_right hx.2 (norm_nonneg c)
    have he : ‖Complex.exp ((x:ℂ)*c)‖=1 := by rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hcre]; simp
    rw [norm_mul,norm_mul,norm_neg,he,one_mul]
    exact mul_le_mul_of_nonneg_right (hAdb _ (h.trans_lt hcnorm)) (norm_nonneg _)
  have hB := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hb hbb (by norm_num : (0:ℝ)∈Icc 0 1) (by norm_num : (1:ℝ)∈Icc 0 1)
  have hBc : ‖B c+1‖≤128/‖K‖*‖c‖ := by simpa [b,hB0,Real.norm_eq_abs] using hB
  have hBsmall : ‖B c+1‖≤1/256 := by
    apply hBc.trans
    have h := mul_le_mul_of_nonneg_left hcb (show 0≤128/‖K‖ by positivity)
    convert h using 1 <;> field_simp [hKp.ne'] <;> ring
  have hPc : ‖P c‖≤1/16 := by
    have ht := norm_add_le (B c+1) (A c-1)
    rw [show B c+1+(A c-1)=P c by unfold B; rw [hce,one_mul]; ring] at ht
    linarith only [ht,hBsmall,hAb c hcnorm]
  have hsball (s : ℂ) (hs : s∈Metric.closedBall c (1/8)) : ‖s‖<‖K‖/2 := by
    have hs' : ‖s-c‖≤1/8 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hs
    have h := norm_add_le (s-c) c
    rw [sub_add_cancel] at h
    linarith only [h,hs',hcb,hKbig]
  have hPnear (s : ℂ) (hs : s∈Metric.closedBall c (1/8)) : ‖1-Complex.exp s*A s‖≤1/2 := by
    have hs' : ‖s-c‖≤1/8 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hs
    have hh := exp_increment14 (s-c) hs'
    rw [Complex.exp_sub,hce,div_one] at hh
    have hexp : ‖Complex.exp s‖≤5/4 := by
      have h := norm_add_le (Complex.exp s-1) 1
      rw [sub_add_cancel,norm_one] at h
      linarith only [h,hh]
    have ht := norm_add_le (Complex.exp s-1) (Complex.exp s*(A s-1))
    rw [show Complex.exp s-1+Complex.exp s*(A s-1)=Complex.exp s*A s-1 by ring,norm_mul,norm_sub_rev] at ht
    have hprod := mul_le_mul hexp (hAb _ (hsball s hs)) (norm_nonneg _) (by norm_num : (0:ℝ)≤5/4)
    linarith only [ht,hh,hprod]
  obtain ⟨s,hs,hPs⟩ := contraction_zero14 P (fun s => Complex.exp s*A s) c (1/8) (by norm_num)
    (fun s hs => hPd s (hsball s hs)) hPnear (by convert hPc using 1 <;> norm_num)
  have hψs := hψ s (hsball s hs)
  refine ⟨ψ s,hψs.1,?_,?_⟩
  · exact (mul_eq_zero.mp hPs).resolve_left hKn
  · rw [hψs.2]
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hs

-- Finite sums of scalar derivatives, written by induction so that the
-- statement is independent of the pointwise-sum notation in mathlib.
theorem finset_hasDerivAt_sum14 {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (g : ι → ℂ) (t : ℂ) (h : ∀ j∈s, HasDerivAt (f j) (g j) t) :
    HasDerivAt (fun z => ∑ j∈s,f j z) (∑ j∈s,g j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasDerivAt_const t (0:ℂ))
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.add h2

namespace Counterexample12

def phase14 (d : Counterexample12) (t : ℂ) : ℂ :=
    (∑ j, Complex.log (1-t*(d.c14 j)⁻¹))/((d.m:ℂ)+1)

def Lprime14 (d : Counterexample12) (t : ℂ) : ℂ :=
    (∑ j, -((t-d.c14 j)⁻¹)^2)/((d.m:ℂ)+1)

theorem phase_zero14 (d : Counterexample12) : d.phase14 0=0 := by simp [phase14]

theorem phase_deriv14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) :
    HasDerivAt d.phase14 (d.L14 t) t := by
  have hp (j : Fin d.m) : HasDerivAt (fun z : ℂ => Complex.log (1-z*(d.c14 j)⁻¹)) (t-d.c14 j)⁻¹ t := by
    have hc := d.crit_radius14 ha j
    have hc0 : 0<‖d.c14 j‖ := by linarith
    have hcn := norm_pos_iff.mp hc0
    have htc : t-d.c14 j≠0 := norm_pos_iff.mp (by linarith only [hc,ht,norm_distance_lower14 t (d.c14 j)])
    have hnorm : ‖t*(d.c14 j)⁻¹‖≤1/2 := by
      rw [norm_mul,norm_inv,← div_eq_mul_inv]
      exact (div_le_iff₀ hc0).2 (by linarith only [hc,ht])
    have hsl := one_sub_slit10 hnorm
    have hh := (((hasDerivAt_id' t).mul_const ((d.c14 j)⁻¹)).const_sub 1).clog hsl
    have hneg : d.c14 j-t≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp htc))
    convert hh using 1 <;> (field_simp [hcn,htc,hneg,Complex.slitPlane_ne_zero hsl] <;> ring)
  have hh := finset_hasDerivAt_sum14 Finset.univ (fun j : Fin d.m => fun z => Complex.log (1-z*(d.c14 j)⁻¹))
    (fun j => (t-d.c14 j)⁻¹) t (fun j _ => hp j)
  exact hh.div_const _

theorem phase_exp14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) :
    Complex.exp (((d.m:ℂ)+1)*d.phase14 t)=d.derivValue14 t/d.derivValue14 0 := by
  have he : ((d.m:ℂ)+1)*d.phase14 t=∑ j, Complex.log (1-t*(d.c14 j)⁻¹) := by
    unfold phase14
    field_simp [degree_complex_ne_zero d.m]
  rw [he,Complex.exp_sum]
  have he' := d.derivative_ratio14 ha 0 (-t) (by simp)
  rw [zero_sub,neg_neg] at he'
  rw [he']
  apply Finset.prod_congr rfl
  intro j _
  have hc := d.crit_radius14 ha j
  have hp : ‖t*(d.c14 j)⁻¹‖≤1/2 := by
    rw [norm_mul,norm_inv,← div_eq_mul_inv]
    exact (div_le_iff₀ (by linarith : 0<‖d.c14 j‖)).2 (by linarith)
  simp only [Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_slit10 hp)),zero_sub,inv_neg] <;> ring

theorem Lprime_deriv14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) :
    HasDerivAt d.L14 (d.Lprime14 t) t := by
  have hp (j : Fin d.m) : HasDerivAt (fun z : ℂ => (z-d.c14 j)⁻¹) (-((t-d.c14 j)⁻¹)^2) t := by
    have hn : t-d.c14 j≠0 := norm_pos_iff.mp (by linarith only [ht,d.crit_radius14 ha j,norm_distance_lower14 t (d.c14 j)])
    have hh := ((hasDerivAt_id' t).sub_const (d.c14 j)).inv hn
    convert hh using 1 <;> (field_simp [hn] <;> ring)
  exact (finset_hasDerivAt_sum14 Finset.univ (fun j : Fin d.m => fun z => (z-d.c14 j)⁻¹)
    (fun j => -((t-d.c14 j)⁻¹)^2) t (fun j _ => hp j)).div_const _

theorem Lprime_bound14 (d : Counterexample12) (ha : d.a≤1/64) (t : ℂ) (ht : ‖t‖≤1/4) : ‖d.Lprime14 t‖≤4 := by
  have hp (j : Fin d.m) : ‖-((t-d.c14 j)⁻¹)^2‖≤4 := by
    have h : 1/2≤‖t-d.c14 j‖ := by linarith only [ht,d.crit_radius14 ha j,norm_distance_lower14 t (d.c14 j)]
    have h' : ‖(t-d.c14 j)⁻¹‖≤2 := by rw [norm_inv,inv_eq_one_div]; exact (div_le_iff₀ (by linarith)).2 (by linarith)
    rw [norm_neg,norm_pow]
    nlinarith only [h',norm_nonneg ((t-d.c14 j)⁻¹),mul_nonneg (sub_nonneg.mpr h') (show 0≤2+‖(t-d.c14 j)⁻¹‖ by positivity)]
  unfold Lprime14
  rw [norm_div,show ‖(d.m:ℂ)+1‖=(d.m:ℝ)+1 from by simpa using degree_norm d.m (1:ℂ)]
  apply (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2
  have hh := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

-- The small-scale local model applied to the actual polynomial.  The
-- phase derivative is uniformly close to one, by L(0) ~ a/2 and L'(0) ~ 0.
theorem near_target_period14 (d : Counterexample12) (ha : d.a≤1/10000)
    (hl : d.a/4≤‖d.L14 0‖) (hlinear : ‖d.Llinear14‖≤1/1000)
    (K : ℂ) (hK : K=((d.m:ℂ)+1)*(d.a:ℂ)*d.L14 0)
    (hKbig : 1≤‖K‖/4) (c : ℂ) (hcre : c.re=0) (hce : Complex.exp c=1)
    (hcb : ‖c‖≤‖K‖/32768) (hcn : 1/8<‖c‖) :
    ∃ i : Fin d.m, d.rootDist14 i≤d.a ∧ ‖((d.m:ℂ)+1)*d.phase14 (d.y i-(d.a:ℂ))-c‖≤1/8 := by
  let a : ℂ := (d.a:ℂ)
  let l : ℂ := d.L14 0
  let p : ℂ → ℂ := fun z => d.value14 (a*z)/(a*d.derivValue14 0)
  let F : ℂ → ℂ := fun z => d.phase14 (a*z)/(a*l)
  let D : ℂ → ℂ := fun z => d.L14 (a*z)/l
  let E : ℂ → ℂ := fun z => a*d.Lprime14 (a*z)/l
  have hsmall : d.a≤1/64 := ha.trans (by norm_num)
  have hane : a≠0 := Complex.ofReal_ne_zero.mpr d.apos.ne'
  have hlpos : 0<‖l‖ := by change d.a/4≤‖l‖ at hl; linarith only [hl,d.apos]
  have hln : l≠0 := norm_pos_iff.mp hlpos
  have hpne : d.derivValue14 0≠0 := d.derivValue_ne14 hsmall 0 (by simp)
  have hK1 : 1≤‖K‖ := by linarith
  have hnorm (z : ℂ) (hz : ‖z‖≤1) : ‖a*z‖≤d.a := by
    rw [norm_mul,show ‖a‖=d.a from Complex.norm_of_nonneg d.apos.le]
    simpa using mul_le_mul_of_nonneg_left hz d.apos.le
  have ht (z : ℂ) (hz : ‖z‖≤1) : ‖a*z‖≤1/4 := (hnorm z hz).trans (ha.trans (by norm_num))
  have hF0 : F 0=0 := by simp [F,d.phase_zero14]
  have hD0 : D 0=1 := by simp [D,l,hln]
  have hp0 : p 0=0 := by simp [p,d.value_zero14]
  have hF (z : ℂ) (hz : ‖z‖≤1) : HasDerivAt F (D z) z := by
    have hh := ((d.phase_deriv14 hsmall (a*z) (ht z hz)).comp z ((hasDerivAt_id' z).const_mul a)).div_const (a*l)
    convert hh using 1 <;> (dsimp [F,D,Function.comp_def]; field_simp [hane,hln] <;> ring)
  have hD (z : ℂ) (hz : ‖z‖≤1) : ‖D z-1‖≤1/100 := by
    have h := d.L_expansion14 hsmall (a*z) (ht z hz)
    have htri := norm_add_le (d.L14 (a*z)-d.L14 0-(a*z)*d.Llinear14) ((a*z)*d.Llinear14)
    rw [show d.L14 (a*z)-d.L14 0-(a*z)*d.Llinear14+(a*z)*d.Llinear14=d.L14 (a*z)-d.L14 0 by ring,norm_mul] at htri
    have hnorm' := hnorm z hz
    have h1 := mul_le_mul hnorm' hlinear (norm_nonneg _) d.apos.le
    have h2 := mul_le_mul hnorm' hnorm' (norm_nonneg _) d.apos.le
    have h3 := mul_le_mul_of_nonneg_left ha d.apos.le
    have hbound : ‖d.L14 (a*z)-l‖≤d.a/400 := by change ‖d.L14 (a*z)-d.L14 0‖≤_; nlinarith only [h,htri,h1,h2,h3,d.apos.le]
    unfold D
    rw [show d.L14 (a*z)/l-1=(d.L14 (a*z)-l)/l by field_simp [hln] <;> ring,norm_div]
    exact (div_le_iff₀ hlpos).2 (by change d.a/4≤‖l‖ at hl; linarith only [hbound,hl])
  have hE (z : ℂ) (hz : ‖z‖≤1) : HasDerivAt D (E z) z := by
    have hh := ((d.Lprime_deriv14 hsmall (a*z) (ht z hz)).comp z ((hasDerivAt_id' z).const_mul a)).div_const l
    convert hh using 1 <;> (dsimp [D,E,Function.comp_def]; ring)
  have hEb (z : ℂ) (hz : ‖z‖≤1) : ‖E z‖≤16 := by
    unfold E
    rw [norm_div,norm_mul,show ‖a‖=d.a from Complex.norm_of_nonneg d.apos.le]
    apply (div_le_iff₀ hlpos).2
    have h := mul_le_mul_of_nonneg_left (d.Lprime_bound14 hsmall (a*z) (ht z hz)) d.apos.le
    change d.a/4≤‖l‖ at hl
    linarith only [h,hl]
  have hphase (z : ℂ) : K*F z=((d.m:ℂ)+1)*d.phase14 (a*z) := by
    rw [hK]
    change ((d.m:ℂ)+1)*a*l*(d.phase14 (a*z)/(a*l))=_
    field_simp [hane,hln] <;> ring
  have hp (z : ℂ) (hz : ‖z‖≤1) : HasDerivAt p (Complex.exp (K*F z)) z := by
    have hh := ((d.value_deriv14 (a*z)).comp z ((hasDerivAt_id' z).const_mul a)).div_const (a*d.derivValue14 0)
    rw [hphase,d.phase_exp14 hsmall (a*z) (ht z hz)]
    convert hh using 1 <;> (dsimp [p,Function.comp_def]; field_simp [hane,hpne] <;> ring)
  obtain ⟨z,hz,hpz,hcz⟩ := local_period_zeros14 p F D E K hK1 hp0 hF0 hD0 hp hF hD hE hEb c hcre hce hcb hcn hKbig
  let t : ℂ := a*z
  have hval : d.value14 t=0 := by
    change d.value14 t/(a*d.derivValue14 0)=0 at hpz
    simpa only [zero_mul] using (div_eq_iff (mul_ne_zero hane hpne)).mp hpz
  have hcz' : ‖((d.m:ℂ)+1)*d.phase14 t-c‖≤1/8 := by rw [hphase] at hcz; exact hcz
  have htn : t≠0 := by
    intro he
    rw [he,d.phase_zero14,mul_zero,zero_sub,norm_neg] at hcz'
    linarith only [hcz',hcn]
  rw [d.value_prod14,Fin.prod_univ_succ,d.z14_zero,sub_zero] at hval
  have hprod := (mul_eq_zero.mp hval).resolve_left htn
  have hex : ∃ i : Fin d.m, t=d.z14 i.succ := by
    by_contra! hn
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hn i))) hprod
  obtain ⟨i,hi⟩ := hex
  have hi' : t=d.y i-(d.a:ℂ) := hi.trans (d.z14_succ i)
  refine ⟨i,?_,?_⟩
  · unfold rootDist14; rw [← hi']; exact hnorm z hz
  · rw [← hi']; exact hcz'

-- A finite packing statement with no floor or rounding API.  If k is
-- below a fixed multiple of m a², k distinct original non-target roots
-- are forced into distance a of the target.
theorem local_count_lower14 (d : Counterexample12) (ha : d.a≤1/10000)
    (hl : d.a/4≤‖d.L14 0‖) (hlinear : ‖d.Llinear14‖≤1/1000)
    (k : ℕ) (hk : 0<k) (hs : (4194304:ℝ)*(k:ℝ)≤d.scale14) : k≤d.closeCount14 1 := by
  classical
  let K : ℂ := ((d.m:ℂ)+1)*(d.a:ℂ)*d.L14 0
  let c : Fin k → ℂ := fun j => ((j.val+1:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have hKnorm : ‖K‖=((d.m:ℝ)+1)*d.a*‖d.L14 0‖ := by
    unfold K
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg d.apos.le,show ‖(d.m:ℂ)+1‖=(d.m:ℝ)+1 from by simpa using degree_norm d.m (1:ℂ)]
  have hKlow : d.scale14/4≤‖K‖ := by
    rw [hKnorm]
    have h := mul_le_mul_of_nonneg_left hl (mul_nonneg (show 0≤(d.m:ℝ)+1 by positivity) d.apos.le)
    unfold scale14
    nlinarith only [h,sq_nonneg d.a]
  have hkR : 1≤(k:ℝ) := by exact_mod_cast hk
  have hKbig : 1≤‖K‖/4 := by linarith only [hKlow,hs,hkR]
  have hc_norm (j : Fin k) : ‖c j‖=((j.val:ℝ)+1)*(2*Real.pi) := by
    unfold c
    simp only [Nat.cast_add,Nat.cast_one,norm_mul,Complex.norm_I,mul_one]
    rw [show ((j.val:ℂ)+1)=(((j.val:ℝ)+1:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_of_nonneg (by positivity : 0≤(j.val:ℝ)+1),show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_of_nonneg Real.pi_pos.le]
  have hc_re (j : Fin k) : (c j).re=0 := by simp [c,Complex.mul_re,Complex.mul_im]
  have hc_exp (j : Fin k) : Complex.exp (c j)=1 := Complex.exp_nat_mul_two_pi_mul_I (j.val+1)
  have hc_big (j : Fin k) : 1/8<‖c j‖ := by
    rw [hc_norm]
    have hh : 1≤(j.val:ℝ)+1 := by linarith [show 0≤(j.val:ℝ) by positivity]
    have hp := mul_le_mul_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    linarith only [hp,Real.pi_gt_three]
  have hc_small (j : Fin k) : ‖c j‖≤‖K‖/32768 := by
    rw [hc_norm]
    have hh : (j.val:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hp := mul_le_mul_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    have hp' := mul_le_mul_of_nonneg_left (show 2*Real.pi≤8 by linarith [Real.pi_lt_four]) (show 0≤(k:ℝ) by positivity)
    linarith only [hp,hp',hKlow,hs]
  have hex (j : Fin k) : ∃ i : Fin d.m, d.rootDist14 i≤d.a ∧ ‖((d.m:ℂ)+1)*d.phase14 (d.y i-(d.a:ℂ))-c j‖≤1/8 :=
    d.near_target_period14 ha hl hlinear K rfl hKbig (c j) (hc_re j) (hc_exp j) (hc_small j) (hc_big j)
  choose i hi using hex
  have hinj : Function.Injective i := by
    intro j l he
    by_contra! hn
    have h1 := (hi j).2
    have h2 := (hi l).2
    rw [he] at h1
    let v := ((d.m:ℂ)+1)*d.phase14 (d.y (i l)-(d.a:ℂ))
    have h := norm_sub_le (v-c l) (v-c j)
    rw [show v-c l-(v-c j)=c j-c l by ring] at h
    have hdist : ‖c j-c l‖≤1/4 := by change ‖v-c j‖≤1/8 at h1; change ‖v-c l‖≤1/8 at h2; linarith only [h,h1,h2]
    have hne : j.val≠l.val := fun h => hn (Fin.ext h)
    have hsep : 1≤ |(j.val:ℝ)-(l.val:ℝ)| := by
      rcases lt_or_gt_of_ne hne with hh|hh
      · have he : (j.val:ℝ)+1≤(l.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
        rw [abs_of_nonpos (by linarith : (j.val:ℝ)-(l.val:ℝ)≤0)]
        linarith
      · have he : (l.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
        rw [abs_of_nonneg (by linarith : 0≤(j.val:ℝ)-(l.val:ℝ))]
        linarith
    have hdist' : ‖c j-c l‖= |(j.val:ℝ)-(l.val:ℝ)| *(2*Real.pi) := by
      have he : c j-c l=(((j.val:ℝ)-(l.val:ℝ):ℝ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by unfold c; push_cast; ring
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hp : ‖(2:ℂ)*(Real.pi:ℂ)*Complex.I‖=2*Real.pi := by
        rw [norm_mul,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_of_nonneg Real.pi_pos.le]
      rw [hp]
    rw [hdist'] at hdist
    have hmul := mul_le_mul_of_nonneg_right hsep (show 0≤2*Real.pi by positivity)
    linarith only [hdist,hmul,Real.pi_gt_three]
  let S := Finset.univ.filter (fun j : Fin d.m => d.rootDist14 j≤1*d.a)
  let f : Fin k → S := fun j => ⟨i j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (hi j).1⟩⟩
  have hf : Function.Injective f := by intro j l h; exact hinj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hf
  change k ≤ S.card
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

end Counterexample12

-- The small-scale contradiction in the exact same normalized interface
-- as the previous scale exclusions.
theorem small_scale_exclusion14 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (ha : Tendsto (fun n => (d n).a) atTop (𝓝 0)) : False := by
  have hs := Counterexample12.small_scale_diverges14 d hm ha
  have hlin := Counterexample12.Llinear_limit14 d hm ha
  have hL := Counterexample12.L_zero_scaled_limit14 d hm ha
  have hsmall : Filter.Eventually (fun n : ℕ => (d n).a≤1/10000) atTop :=
    (ha.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/10000))).mono (fun _ h => h.le)
  have hlog : Filter.Eventually (fun n : ℕ => (d n).a≤Real.exp (-16777218)) atTop :=
    (ha.eventually (eventually_lt_nhds (Real.exp_pos (-16777218)))).mono (fun _ h => h.le)
  have hsc : Filter.Eventually (fun n : ℕ => (16777216:ℝ)≤(d n).scale14) atTop := hs.eventually (eventually_ge_atTop _)
  have hl : Filter.Eventually (fun n : ℕ => ‖(d n).Llinear14‖≤1/1000) atTop := by
    have h := Metric.tendsto_nhds.1 hlin (1/1000) (by norm_num)
    exact (h.mono (fun _ hn => le_of_lt (by simpa only [dist_zero_right] using hn)))
  have hfirst : Filter.Eventually (fun n : ℕ => ‖(d n).L14 0/((d n).a:ℂ)-(1:ℂ)/2‖<1/4) atTop := by
    have h := Metric.tendsto_nhds.1 hL (1/4) (by norm_num)
    simpa only [dist_eq_norm] using h
  have hEv : Filter.Eventually (fun n : ℕ => False) atTop := by
    filter_upwards [hsmall,hlog,hsc,hl,hfirst] with n hn hlogn hsn hln hfirstn
    let z := d n
    have hLlow : z.a/4≤‖z.L14 0‖ := by
      have ht := norm_sub_le (z.L14 0/(z.a:ℂ)) (z.L14 0/(z.a:ℂ)-(1:ℂ)/2)
      rw [show z.L14 0/(z.a:ℂ)-(z.L14 0/(z.a:ℂ)-(1:ℂ)/2)=(1:ℂ)/2 by ring,
        norm_div,norm_one,show ‖(2:ℂ)‖=2 from by norm_num,norm_div,Complex.norm_of_nonneg z.apos.le] at ht
      change ‖z.L14 0/(z.a:ℂ)-(1:ℂ)/2‖<1/4 at hfirstn
      have hq : 1/4≤‖z.L14 0‖/z.a := by linarith only [ht,hfirstn]
      have h := (le_div_iff₀ z.apos).1 hq
      linarith only [h]
    have hlg := Real.log_le_log z.apos hlogn
    rw [Real.log_exp] at hlg
    have hlogbig : (16777216:ℝ)≤-Real.log z.a-2 := by linarith only [hlg]
    have hcount := z.closeCount_bound14 (hn.trans (by norm_num)) 1 (by norm_num)
    rw [one_mul] at hcount
    let k : ℕ := z.closeCount14 1+1
    have hk : 0<k := by unfold k; omega
    have hc := mul_le_mul_of_nonneg_left hlogbig (show 0≤(z.closeCount14 1:ℝ) by positivity)
    have hbound : (16777216:ℝ)*(z.closeCount14 1:ℝ)≤2*z.scale14 := by
      change z.a≤1/10000 at hn
      change (16777216:ℝ)≤z.scale14 at hsn
      linarith only [hc,hcount,hn,hsn]
    have hkbound : (4194304:ℝ)*(k:ℝ)≤z.scale14 := by
      unfold k
      push_cast
      change (16777216:ℝ)≤z.scale14 at hsn
      linarith only [hbound,hsn]
    have hcontra := z.local_count_lower14 hn hLlow hln k hk hkbound
    unfold k at hcontra
    omega
  exact hEv.exists.elim (fun _ h => h)

-- Actual balanced normalized counterexamples, with Schur weights obtained
-- from the previously verified Malamud--Pereira factorization.
theorem small_scale_normalized_exclusion14
    (m : ℕ → ℕ) (a : ℕ → ℝ) (y v : ∀ n, Fin (m n) → ℂ)
    (hmpos : ∀ n : ℕ, 0 < m n) (ha : ∀ n : ℕ, 0≤a n)
    (hb : ∀ n, otherBudget (y n) 0 = (m n:ℝ)+1)
    (hex : ∀ n (w : ℂ), Critical (a n:ℂ) (y n) w → 1<‖gcCentre (m n) (a n:ℂ)-w‖)
    (hv : ∀ n i, y n i≠0 → v n i=unitDirection7 (y n i))
    (hvn : ∀ n i, ‖v n i‖≤1) (hvs : ∀ n, ‖∑ i, v n i‖≤1)
    (hm : Tendsto m atTop atTop)
    (ha0 : Tendsto a atTop (𝓝 0)) : False := by
  classical
  let w : ∀ n, Fin (m n) → ℂ := fun n => Classical.choose (malamud_pereira8C (a n:ℂ) (y n))
  have hW (n : ℕ) : CriticalFactorization (a n:ℂ) (y n) (w n) ∧ Nonempty (SchurWeights8 (allRoots8 (a n:ℂ) (y n)) (w n)) :=
    Classical.choose_spec (malamud_pereira8C (a n:ℂ) (y n))
  let S : ∀ n, SchurWeights8 (allRoots8 (a n:ℂ) (y n)) (w n) := fun n => Classical.choice (hW n).2
  have hx (n : ℕ) (j : Fin (m n)) : 1<‖(realCentre8 (m n) (a n):ℂ)-w n j‖ := by
    rw [realCentre8_cast]
    exact hex n (w n j) (critical_of_factorization _ _ _ (hW n).1 j)
  have ha' (n : ℕ) : 0<a n := by
    by_contra! hn
    have haz : a n=0 := le_antisymm hn (ha n)
    have hc : realCentre8 (m n) (a n)=0 := by rw [haz]; simp [realCentre8]
    have hB := normalized_critical_budget8 (a n) (y n) (w n) (ha n) (hb n) (S n)
    rw [hc,add_zero] at hB
    have hp (j : Fin (m n)) : 0<‖w n j‖-1 := by
      have ht := hx n j
      rw [hc,Complex.ofReal_zero,zero_sub,norm_neg] at ht
      linarith
    have hs : 0<∑ j, (‖w n j‖-1) := Finset.sum_pos (fun j _ => hp j) ⟨⟨0,hmpos n⟩,Finset.mem_univ _⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    linarith
  let d : ℕ → Counterexample12 := fun n => {
    m := m n, mpos := hmpos n, a := a n, apos := ha' n,
    y := y n, w := w n, v := v n, budget := hb n,
    factor := (hW n).1, weights := S n, excluded := hx n,
    direction := hv n, direction_norm := hvn n, direction_sum := hvs n }
  exact small_scale_exclusion14 d hm ha0

end
end Borcea

#print axioms Borcea.small_log_lower14
#print axioms Borcea.small_radial_loss14
#print axioms Borcea.small_radius_sqrt_loss14
#print axioms Borcea.small_shift_log14
#print axioms Borcea.small_shift_norm14
#print axioms Borcea.Counterexample12.scale_nonneg14
#print axioms Borcea.Counterexample12.centre_gap14
#print axioms Borcea.Counterexample12.critDist_lower14
#print axioms Borcea.Counterexample12.critDist_pos14
#print axioms Borcea.Counterexample12.target_derivative_product14
#print axioms Borcea.Counterexample12.translated_product14
#print axioms Borcea.Counterexample12.rootDist_pos14
#print axioms Borcea.Counterexample12.translated_log_product14
#print axioms Borcea.Counterexample12.translated_log_lower14
#print axioms Borcea.Counterexample12.direction_re_bound14
#print axioms Borcea.Counterexample12.logLoss_point14
#print axioms Borcea.Counterexample12.logLoss_nonneg14
#print axioms Borcea.Counterexample12.logLoss_sum14
#print axioms Borcea.Counterexample12.scale_lower14
#print axioms Borcea.Counterexample12.sqrtLoss_bound14
#print axioms Borcea.Counterexample12.rootDist_sum14
#print axioms Borcea.Counterexample12.radial_weighted14
#print axioms Borcea.Counterexample12.logLoss_close14
#print axioms Borcea.Counterexample12.closeCount_bound14
#print axioms Borcea.angular_row_identity14
#print axioms Borcea.radial_angle_young14
#print axioms Borcea.unweighted_angle14
#print axioms Borcea.weighted_cauchy14
#print axioms Borcea.unit14_norm
#print axioms Borcea.unit14_scale
#print axioms Borcea.Counterexample12.z14_zero
#print axioms Borcea.Counterexample12.z14_succ
#print axioms Borcea.Counterexample12.r14_zero
#print axioms Borcea.Counterexample12.r14_succ
#print axioms Borcea.Counterexample12.r14_sum
#print axioms Borcea.Counterexample12.radialError_sum14
#print axioms Borcea.Counterexample12.delta_nonneg14
#print axioms Borcea.Counterexample12.row_radial_sum14
#print axioms Borcea.Counterexample12.row_radial_le14
#print axioms Borcea.Counterexample12.critical_radial_bounds14
#print axioms Borcea.Counterexample12.angle_le14
#print axioms Borcea.Counterexample12.angular_identity14
#print axioms Borcea.Counterexample12.angular_weighted_bound14
#print axioms Borcea.Counterexample12.angular_square_bound14
#print axioms Borcea.Counterexample12.angular_cross_bound14
#print axioms Borcea.Counterexample12.angular_L1_bound14
#print axioms Borcea.Counterexample12.radial_coupling14
#print axioms Borcea.Counterexample12.radial_L1_bound14
#print axioms Borcea.Counterexample12.original_radial_L1_bound14
#print axioms Borcea.Counterexample12.small_scale_diverges14
#print axioms Borcea.log_distance_compare14
#print axioms Borcea.norm_distance_lower14
#print axioms Borcea.Counterexample12.value_prod14
#print axioms Borcea.Counterexample12.derivValue_prod14
#print axioms Borcea.Counterexample12.crit_radius14
#print axioms Borcea.Counterexample12.derivValue_ne14
#print axioms Borcea.Counterexample12.value_zero14
#print axioms Borcea.Counterexample12.value_deriv14
#print axioms Borcea.Counterexample12.derivativeValue_hasDeriv14
#print axioms Borcea.Counterexample12.G_deriv_zero14
#print axioms Borcea.Counterexample12.G_diff14
#print axioms Borcea.Counterexample12.derivative_ratio14
#print axioms Borcea.Counterexample12.dir_log_upper14
#print axioms Borcea.Counterexample12.log_direction_coupling14
#print axioms Borcea.Counterexample12.G_growth14
#print axioms Borcea.norm_one_sub_exp14
#print axioms Borcea.Counterexample12.L_sum14
#print axioms Borcea.Counterexample12.derivative_ratio_decay14
#print axioms Borcea.Counterexample12.G_slope_bound14
#print axioms Borcea.conjugate_direction14
#print axioms Borcea.Counterexample12.G_cauchy_slope14
#print axioms Borcea.Counterexample12.L_expansion14
#print axioms Borcea.Counterexample12.L_zero_bound14
#print axioms Borcea.Counterexample12.Llinear_limit14

#print axioms Borcea.Counterexample12.direction_shift_error14
#print axioms Borcea.Counterexample12.direction_shift_sum14
#print axioms Borcea.Counterexample12.original_direction_defect14
#print axioms Borcea.Counterexample12.direction_square_diff14
#print axioms Borcea.Counterexample12.direction_L1_shift14
#print axioms Borcea.Counterexample12.direction_square_transport14
#print axioms Borcea.Counterexample12.inverse_direction_error14
#print axioms Borcea.Counterexample12.inverse_square_moment14
#print axioms Borcea.direction_re_identity14
#print axioms Borcea.Counterexample12.direction_first_moment14
#print axioms Borcea.Counterexample12.translated_centroid_error14
#print axioms Borcea.Counterexample12.L_zero_first_error14
#print axioms Borcea.Counterexample12.L_zero_scaled_limit14
#print axioms Borcea.contraction_zero14
#print axioms Borcea.near_identity_inverse14
#print axioms Borcea.exp_increment14
#print axioms Borcea.local_period_zeros14
#print axioms Borcea.finset_hasDerivAt_sum14
#print axioms Borcea.Counterexample12.phase_zero14
#print axioms Borcea.Counterexample12.phase_deriv14
#print axioms Borcea.Counterexample12.phase_exp14
#print axioms Borcea.Counterexample12.Lprime_deriv14
#print axioms Borcea.Counterexample12.Lprime_bound14
#print axioms Borcea.Counterexample12.near_target_period14
#print axioms Borcea.Counterexample12.local_count_lower14
#print axioms Borcea.small_scale_exclusion14
#print axioms Borcea.small_scale_normalized_exclusion14
