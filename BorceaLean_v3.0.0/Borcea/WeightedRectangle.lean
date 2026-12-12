import Borcea.LogDisk

/-!
# A rectangle from the critical radii

In the notation of Section 6, keep the weight attached to g throughout,
so the quantity used below is g = a q - 1. For Im q nonnegative the
identity Im g Re q = Im q + Im q Re g gives the pointwise imaginary
bound without any division by the weight. Reflecting all real parts
to the right half-plane before using the triangle inequality gives
the square root in the aggregate bound.
-/
namespace Borcea
open Finset
noncomputable section
variable {m : ℕ} {a x : ℝ} {w : Fin m → ℂ}

private theorem chi_bounds {q χ : ℂ} (hq : ‖q‖ ≤ 1)
    (hx : 0 ≤ x) (hx' : x < 1) (he : χ*(1-(x:ℂ)*q) = q-x) :
    ‖χ‖ ≤ 1 ∧ χ.re ≤ q.re ∧ 0 ≤ q.im * χ.im ∧ (0 ≤ q.im → 0 ≤ χ.im) := by
  have hp : 0 < 1-x*q.re :=
    sub_pos.mpr ((mul_le_of_le_one_right hx (q.re_le_norm.trans hq)).trans_lt hx')
  have hn : 1-(x:ℂ)*q ≠ 0 := by
    intro hh
    have ht := congrArg Complex.re hh
    simp at ht
    linarith
  have hχ : ‖χ‖ ≤ 1 := by
    have hd : ‖1 - (x : ℂ)*q‖^2 - ‖q - (x : ℂ)‖^2 =
        (1-x^2)*(1-‖q‖^2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hm : ‖q - (x:ℂ)‖ ≤ ‖1-(x:ℂ)*q‖ :=
      le_of_sq_le_sq (sub_nonneg.mp (hd.symm ▸ mul_nonneg (by nlinarith : 0 ≤ 1-x^2)
        (by nlinarith [norm_nonneg q] : 0 ≤ 1-‖q‖^2))) (norm_nonneg _)
    rw [← he, norm_mul] at hm
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hm) (norm_pos_iff.mpr hn)
  have hr : χ.re ≤ q.re := by
    have hi : (χ*q).re ≤ 1 := (χ*q).re_le_norm.trans (by
      rw [norm_mul]
      exact
        (mul_le_of_le_one_right (norm_nonneg χ) hq).trans hχ)
    have hr := congrArg Complex.re (show χ-q = (x:ℂ)*(χ*q-1) by linear_combination he)
    rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.sub_re,Complex.one_re] at hr
    nlinarith
  have hi : (1-x*q.re)*χ.im = q.im*(1+x*χ.re) := by
    have hv := congrArg Complex.im he
    simp at hv
    linarith
  have hp' : 0 ≤ 1+x*χ.re := by
    have hge := (abs_le.mp ((Complex.abs_re_le_norm χ).trans hχ)).1
    nlinarith
  refine ⟨hχ,hr,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [← mul_assoc, mul_comm _ q.im, mul_assoc, hi]
    nlinarith [mul_nonneg (sq_nonneg q.im) hp']
  · intro hq'
    exact nonneg_of_mul_nonneg_right (hi.symm ▸ mul_nonneg hq' hp') hp

private theorem weighted_point {q χ : ℂ} (ha : 1 < a) (hq : ‖q‖ ≤ 1)
    (hx : 0 ≤ x) (hx' : x < 1) (he : χ*(1-(x:ℂ)*q) = q-x) :
    let g := (a:ℂ)*q-1
    (g*χ).re ≤ |g.re| ∧
    (g*χ).im ≤ q.im + |g.re| + g.re + ‖g‖ - g.im := by
  intro g
  obtain ⟨hχ,hr,hi,hp⟩ := chi_bounds hq hx hx' he
  have hg : g.im = a*q.im := by simp [g]
  refine ⟨?_,?_⟩
  · rw [Complex.mul_re,hg,mul_assoc]
    refine (sub_le_self _ (mul_nonneg (by linarith) hi)).trans ?_
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact
        mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm χ).trans hχ))
  by_cases hqp : 0 ≤ q.im
  · have ha' : 0 ≤ g.im := hg.symm ▸ mul_nonneg (by linarith : 0 ≤ a) hqp
    have hi' : g.im*q.re = q.im + q.im*g.re := by simp [g]; ring
    have hsum : |(χ.im+q.im)-1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp hqp,χ.im_le_norm,q.im_le_norm]
    have hb : g.re*((χ.im+q.im)-1) ≤ |g.re| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hsum)
    rw [Complex.mul_im]
    linarith [mul_le_mul_of_nonneg_left hr ha', g.im_le_norm]
  · have hle : (g*χ).im ≤ ‖g‖ :=
      (g*χ).im_le_norm.trans (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hχ)
    rw [hg]
    nlinarith [neg_le_abs g.re]

private theorem reflected_sum (g : Fin m → ℂ) {d : ℝ}
    (hi : (∑ i, g i).im = (m:ℝ)*d) (hn : (∑ i, ‖g i‖) ≤ (m:ℝ)) :
    (∑ i, |(g i).re|) ≤ (m:ℝ)*Real.sqrt (1-d^2) := by
  let f : Fin m → ℂ := fun i => ⟨|(g i).re|,(g i).im⟩
  have hn' : ‖∑ i, f i‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hn)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [f]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn' 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum] at hh
  rw [Complex.im_sum] at hi
  dsimp [f] at hh
  rw [hi] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hv : 1-d^2 ≤ Real.sqrt (1-d^2)^2 := by
    rcases le_total 0 (1-d^2) with h|h
    · exact (Real.sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (m:ℝ))]

def rectK₀ (a : ℝ) (μ : ℂ) : ℝ := Real.sqrt (1-(a*μ.im)^2)

def rectK₁ (a : ℝ) (μ : ℂ) : ℝ := min 1 (μ.im+rectK₀ a μ + a*μ.re-a*μ.im)

theorem weighted_rectangle (hm : 0 < m) (ha : 1 < a)
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hx : 0 ≤ x) (hx' : x < 1) :
    (weightedError a w x).re ≤ (m:ℝ)*rectK₀ a (primitiveMean a w) ∧
    (weightedError a w x).im ≤ (m:ℝ)*rectK₁ a (primitiveMean a w) := by
  let q := reciprocal8 a w
  let χ := fun i => (q i-x)/(1-(x:ℂ)*q i)
  let g := fun i => (a:ℂ)*q i-1
  let μ := primitiveMean a w
  have hs : (∑ i, q i) = (m:ℂ)*μ :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)).symm
  have hg : (∑ i, g i) = (m:ℂ)*((a:ℂ)*μ-1) := by
    unfold g
    rw [sum_sub_distrib,← Finset.mul_sum,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hi : (∑ i, g i).im = (m:ℝ)*(a*μ.im) := by rw [hg]; simp
  have hr : (∑ i, g i).re = (m:ℝ)*(a*μ.re-1) := by rw [hg]; simp
  have hq : (∑ i, q i).im = (m:ℝ)*μ.im := by rw [hs]; simp
  have hn : (∑ i, ‖g i‖) ≤ (m:ℝ) := by
    refine (sum_le_sum fun i _ => ?_).trans hw
    unfold g q
    rw [norm_sub_rev,primitive_far_factor hd i]
    exact mul_le_of_le_one_right (norm_nonneg _) (primitive_reciprocal_le hd i)
  have hb := reflected_sum g hi hn
  have he (i : Fin m) : χ i * (1-(x:ℂ)*q i) = q i-x :=
    div_mul_cancel₀ _ (parts_factor_ne hd hx hx' i)
  have hp i := weighted_point ha (primitive_reciprocal_le hd i) hx hx' (he i)
  change (∑ i, g i*χ i).re ≤ _ ∧ (∑ i, g i*χ i).im ≤ _
  constructor
  · rw [Complex.re_sum]
    exact (sum_le_sum (fun i _ => (hp i).1)).trans hb
  · unfold rectK₁
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg m), mul_one]
    refine le_min ((Complex.im_le_norm _).trans ((weighted_error_le hd hx hx').trans hw)) ?_
    rw [Complex.im_sum]
    refine (sum_le_sum (fun i _ => (hp i).2)).trans ?_
    change (∑ i, ((q i).im + |(g i).re| + (g i).re + ‖g i‖ - (g i).im)) ≤ _
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← Complex.im_sum, ← Complex.im_sum, ← Complex.re_sum, hq,hr,hi]
    change _ ≤ (m:ℝ)*(μ.im + Real.sqrt (1-(a*μ.im)^2) + a*μ.re - a*μ.im)
    linarith only [hb,hn]
end
end Borcea
