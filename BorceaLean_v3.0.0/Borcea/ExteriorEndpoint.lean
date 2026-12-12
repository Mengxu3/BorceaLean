import Borcea.Translated
import Borcea.ProjectionApprox
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The endpoints beyond radius two

The first affine support uses six tangents to the exponential on
0 ≤ R ≤ 3. The squared distance is affine in d and convex in R,
so the four corners suffice on each interval.
-/
namespace Borcea.Exterior
open Projection
set_option maxRecDepth 20000
noncomputable section

private theorem tangent {w c : ℚ} (hw : 0 < w) (hc : w ≤ expLow c) (x : ℝ) :
    (w:ℝ)*(1+x-c) ≤ Real.exp x := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  have hl := (Real.log_le_iff_le_exp hp).mpr ((Rat.cast_le.mpr hc).trans (expLow_le c))
  calc
    _ ≤ (w:ℝ)*Real.exp (x-Real.log w) := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (x-Real.log w)]) hp.le
    _ = _ := by rw [Real.exp_sub,Real.exp_log hp,mul_div_cancel₀ _ hp.ne']

private def gapQ (w c R d : ℚ) :=
  w*(1+2*((115/100-295/1000*d)*R-1-8/100*d)-c) - (R^2-6/10*d*R+9/100)

private def ok (l u w c : ℚ) : Bool :=
  decide (l < u ∧ 0 < w ∧ w ≤ expLow c ∧ 0 ≤ gapQ w c l (-1) ∧ 0 ≤ gapQ w c u (-1) ∧
    0 ≤ gapQ w c l 1 ∧ 0 ≤ gapQ w c u 1)

private def gap (w c R d : ℝ) :=
  w*(1+2*((115/100-295/1000*d)*R-1-8/100*d)-c) - (R^2-6/10*d*R+9/100)

private theorem along {w c d l u : ℚ} {R : ℝ} (hl : (l:ℝ) ≤ R) (hu : R ≤ (u:ℝ))
    (hlt : l < u) (h₀ : 0 ≤ gapQ w c l d) (h₁ : 0 ≤ gapQ w c u d) :
    0 ≤ gap w c R d := by
  have lift (x : ℚ) (h : 0 ≤ gapQ w c x d) : 0 ≤ gap w c x d := by
    have he := (Rat.cast_le (K:=ℝ)).mpr h
    unfold gapQ at he
    push_cast at he
    exact he
  have ht : 0 < (u:ℝ)-l := sub_pos.mpr (Rat.cast_lt.mpr hlt)
  have h0 := mul_nonneg (sub_nonneg.mpr hu) (lift l h₀)
  have h1 := mul_nonneg (sub_nonneg.mpr hl) (lift u h₁)
  have h2 := mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  apply nonneg_of_mul_nonneg_right _ ht
  unfold gap at *
  linarith only [h0,h1,h2]

private theorem cell (l u w c : ℚ) {R d : ℝ} (hl : (l:ℝ) ≤ R) (hu : R ≤ (u:ℝ))
    (hd : -1 ≤ d) (hd' : d ≤ 1) (ho : ok l u w c) :
    R^2-6/10*d*R+9/100 ≤ Real.exp (2*((115/100-295/1000*d)*R-1-8/100*d)) := by
  simp only [ok,decide_eq_true_eq] at ho
  obtain ⟨ht,hw,hc,ha,hb,hp,hq⟩ := ho
  have h1 := mul_nonneg (sub_nonneg.mpr hd') (along hl hu ht ha hb)
  have h2 := mul_nonneg (show 0 ≤ 1+d by linarith) (along hl hu ht hp hq)
  refine le_trans ?_ (tangent hw hc _)
  unfold gap at h1 h2
  push_cast at h1 h2
  linarith only [h1,h2]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private theorem support : DoubleSupport (3/10) (295/1000) 0 (295/1000)
    (85/100) (115/100) (-1) (-(8/100)) 0 := by
  intro R d f hR hdf
  have hd : -1 ≤ d := by nlinarith [sq_nonneg f]
  have hd' : d ≤ 1 := by nlinarith [sq_nonneg f]
  have hs : (R-3/10*d)^2+(3/10)^2*f^2 = R^2-6/10*d*R+9/100 := by linarith only [hdf]
  have hb : Real.sqrt ((R-3/10*d)^2+(3/10)^2*f^2) ≤ R+3/10 := by
    rw [Real.sqrt_le_iff,hs]; constructor <;> nlinarith
  have hrd := mul_le_mul_of_nonneg_right hd' hR
  constructor
  · by_cases h : R ≤ 3
    · rw [Real.sqrt_le_iff,hs]
      refine ⟨(Real.exp_pos _).le,?_⟩
      rw [sq (Real.exp _),← Real.exp_add,← two_mul]
      simp only [zero_mul,add_zero,sub_zero,← sub_eq_add_neg,neg_mul]
      rcases le_total R (22/100) with h0|h0
      · exact cell 0 (22/100) (19/100) (-1660/1000) (by push_cast; linarith)
          (by push_cast; linarith) hd hd' (by decide +kernel)
      rcases le_total R (45/100) with h1|h1
      · exact cell (22/100) (45/100) (44/100) (-820/1000) (by push_cast; linarith)
          (by push_cast; linarith) hd hd' (by decide +kernel)
      rcases le_total R (81/100) with h2|h2
      · exact cell (45/100) (81/100) (64/100) (-446/1000) (by push_cast; linarith)
          (by push_cast; linarith) hd hd' (by decide +kernel)
      rcases le_total R (135/100) with h3|h3
      · exact cell (81/100) (135/100) (95/100) (-51/1000) (by push_cast; linarith)
          (by push_cast; linarith) hd hd' (by decide +kernel)
      rcases le_total R (18/10) with h4|h4
      · exact cell (135/100) (18/10) (15/10) (406/1000) (by push_cast; linarith)
          (by push_cast; linarith) hd hd' (by decide +kernel)
      exact cell (18/10) 3 (25/10) (917/1000) (by push_cast; linarith)
        (by push_cast; linarith) hd hd' (by decide +kernel)
    refine hb.trans (le_trans ?_ (tangent (w:=2) (c:=7/10) (by norm_num) (by decide +kernel) _))
    push_cast
    linarith
  · refine hb.trans (le_trans ?_ (tangent (w:=15/10) (c:=41/100) (by norm_num) (by decide +kernel) _))
    push_cast
    linarith

private theorem log_lower (x y : ℚ) (hp : 0 < x) (h : 1 ≤ x*expLow (-y)) :
    (y:ℝ) ≤ Real.log x := by
  have hx : 0 < (x:ℝ) := by exact_mod_cast hp
  have he : 1 ≤ (x:ℝ)*Real.exp ((-y:ℚ):ℝ) :=
    le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (expLow_le _) hx.le)
  rw [Rat.cast_neg,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at he
  exact (Real.le_log_iff_exp_le hx).mpr he

private theorem exp_bound {x : ℝ} (a b : ℚ) (hx : x ≤ -(a:ℝ)) (hb : 0 < b)
    (h : b ≤ expLow a) : Real.exp x ≤ (b:ℝ)⁻¹ := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) ((Rat.cast_le.mpr h).trans (expLow_le a))

theorem endpoint_small {m : ℕ} (r : Residual m) (hm : 29 ≤ m)
    (ha : 2 ≤ r.a) (hb : r.a ≤ 3) (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((3/10:ℝ):ℂ)‖ ≤ 4/1000*r.a := by
  have hm' : 29 ≤ (m:ℝ) := by exact_mod_cast hm
  have h5 := log_lower 5 (3/2) (by norm_num) (by decide +kernel)
  push_cast at h5
  have hl : ((m:ℝ)+1)*(295/1000)*(5-(5:ℝ)⁻¹) ≤ m*Real.log 5 := by
    linarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (m:ℝ))]
  refine (r.translated (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hl support).trans ?_
  have hq := (primitiveMean r.a r.w).re_le_norm.trans hmean
  rw [mul_comm (4/1000:ℝ)]
  apply mul_le_mul (by linarith) _ (Real.exp_pos _).le r.pos.le
  refine (exp_bound (58/10) 250 ?_ (by norm_num) (by decide +kernel)).trans (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show 11/10 ≤ r.a-(primitiveMean r.a r.w).re by linarith)
    (show 0 ≤ (m:ℝ)+1 by positivity)]

private theorem chord {y r : ℝ} (hy : 1 ≤ y) (hr : 0 ≤ r) (he : 3 ≤ y+r) :
    1-r/2 ≤ Real.log y := by
  have h3 := log_lower 3 1 (by norm_num) (by decide +kernel)
  push_cast at h3
  rcases le_total y 3 with h|h
  · have hh := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show (3:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show 0 ≤ (3-y)/2 by linarith) (show 0 ≤ (y-1)/2 by linarith) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show (3-y)/2*1+(y-1)/2*3 = y by ring, Real.log_one] at hh
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (y-1)/2 by linarith)]
  · linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) h]

theorem endpoint_large {m : ℕ} (r : Residual m) (hm : 29 ≤ m) (ha : 3 < r.a) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval 0‖ ≤ 1/100000*r.a := by
  have ht : ‖(targetPolynomial (r.a:ℂ) r.y).eval 0‖ ≤ 1 := by
    have hg := amgm_fin_pow (Nat.succ_pos m)
      (fun i => ‖allRoots8 (r.a : ℂ) r.y i‖) (fun _ => norm_nonneg _)
    have hfull : ‖(r.a:ℂ)‖ + otherBudget r.y 0 = (m:ℝ)+1 := by
      simpa only [totalBudget,sub_zero] using r.budget
    have hn : (m:ℝ)+1 ≠ 0 := by positivity
    rw [allRoots8_norm_sum,hfull,Nat.cast_succ,div_self hn,one_pow] at hg
    simpa only [target_as_full_product8,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,zero_sub,norm_prod,norm_neg] using hg
  have hp : endpointPi9 r.a r.w = Real.exp (-(∑ j, Real.log ‖(r.a:ℂ)-r.w j‖)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, endpointPi9]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le (r.closed j)), reciprocal8, norm_inv]
  rw [hp]
  have hb (j : Fin m) : 1-‖r.w j‖/2 ≤ Real.log ‖(r.a:ℂ)-r.w j‖ := by
    apply chord (r.closed j) (norm_nonneg _)
    have hh := norm_sub_norm_le (r.a:ℂ) (r.w j)
    rw [Complex.norm_of_nonneg r.pos.le] at hh
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_div] at hs
  have hm' : 29 ≤ (m:ℝ) := by exact_mod_cast hm
  refine (mul_le_of_le_one_right (Real.exp_pos _).le ht).trans ?_
  refine (exp_bound (29/2) 100000 ?_ (by norm_num) (by decide +kernel)).trans ?_
  · push_cast; linarith [r.sum_norm]
  · push_cast; linarith
end
end Borcea.Exterior
