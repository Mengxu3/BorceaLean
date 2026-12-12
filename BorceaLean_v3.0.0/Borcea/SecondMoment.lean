import Borcea.Step5
import Borcea.MomentBounds

/-!
# Exclusion outside the offset disk by two reciprocal moments

For the affine product formula of the derivative, the sum of squared
factor norms bounds the product and each product with one factor
deleted. The latter controls the second logarithmic derivative.
-/
open Polynomial Finset
namespace Borcea.BoxCheck
noncomputable section

variable {m : ℕ}

private theorem product_amgm {s : Finset (Fin m)} (hs : 0 < s.card)
    (f : Fin m → ℂ) {B : ℝ} (hf : ∑ j ∈ s, ‖f j‖^2 ≤ B) :
    ‖∏ j ∈ s, f j‖^2 ≤ (B / s.card) ^ s.card := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) (fun j => ‖f j‖^2)
    (by intros; positivity) (by simpa using hp) (fun j _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have hn : 0 ≤ ∏ j ∈ s, ‖f j‖^2 := prod_nonneg (fun j _ => sq_nonneg _)
  have ha : 0 ≤ (∑ j ∈ s, ‖f j‖^2) / s.card :=
    div_nonneg (sum_nonneg (fun j _ => sq_nonneg _)) hp.le
  have hh := (Real.rpow_inv_le_iff_of_pos hn ha hp).mp h
  rw [Real.rpow_natCast] at hh
  rw [norm_prod, ← prod_pow]
  exact hh.trans (pow_le_pow_left₀ ha (div_le_div_of_nonneg_right hf hp.le) _)

private theorem first_log {x : Fin m → ℂ} {z : ℂ}
    (hn : ∀ i, x i-z ≠ 0) (s : Finset (Fin m)) :
    (derivative (∏ i ∈ s, (X-C (x i)))).eval z =
      -(∑ i ∈ s, (x i-z)⁻¹) * (∏ i ∈ s, (X-C (x i))).eval z := by
  have hd : derivative (∏ i ∈ s, (X-C (x i))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (X-C (x j)) := by
    have h := Polynomial.derivative_prod (s := s.val) (f := fun i => X-C (x i))
    simp only [Polynomial.derivative_X_sub_C, mul_one] at h
    exact h
  rw [hd, eval_finset_sum, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← mul_prod_erase s (fun j => z-x j) hi, ← mul_assoc, neg_inv, neg_sub,
    inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hn i)))), one_mul]

/-- The two logarithmic derivatives, written without division by the
polynomial value. Multiplicities are encoded by the labels. -/
theorem offset_log_derivatives {x : Fin m → ℂ} {A z : ℂ} {P : Polynomial ℂ}
    (hP : P = C A * ∏ i, (X-C (x i))) (hn : ∀ i, x i-z ≠ 0) :
    P.derivative.eval z = -(∑ i, (x i-z)⁻¹) * P.eval z ∧
    P.derivative.derivative.eval z =
      ((∑ i, (x i-z)⁻¹)^2 - ∑ i, ((x i-z)⁻¹)^2) * P.eval z := by
  let g := fun s : Finset (Fin m) => ∏ i ∈ s, (X-C (x i))
  have hd : (g univ).derivative = ∑ i, g (univ.erase i) := by
    have h := Polynomial.derivative_prod (s := (univ : Finset (Fin m)).val)
      (f := fun i => X-C (x i))
    simp only [Polynomial.derivative_X_sub_C, mul_one] at h
    exact h
  let T := ∑ i, (x i-z)⁻¹
  have he (i : Fin m) :
      (g (univ.erase i)).derivative.eval z =
        (T * (x i-z)⁻¹ - ((x i-z)⁻¹)^2) * (g univ).eval z := by
    have hs : ∑ j ∈ univ.erase i, (x j-z)⁻¹ = T - (x i-z)⁻¹ :=
      eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
    have herase : (g (univ.erase i)).eval z = -(x i-z)⁻¹ * (g univ).eval z := by
      simp only [g, eval_prod, eval_sub, eval_X, eval_C]
      rw [← mul_prod_erase univ (fun j => z-x j) (mem_univ i), ← mul_assoc,
        neg_inv, neg_sub,
        inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hn i)))), one_mul]
    have h₁ : (g (univ.erase i)).derivative.eval z =
        -(∑ j ∈ univ.erase i, (x j-z)⁻¹) * (g (univ.erase i)).eval z :=
      first_log hn _
    rw [h₁, hs, herase]
    ring
  have h₂ : (g univ).derivative.derivative.eval z =
      (T^2 - ∑ i, ((x i-z)⁻¹)^2) * (g univ).eval z := by
    rw [hd, map_sum, eval_finset_sum]
    simp_rw [he]
    rw [← sum_mul, sum_sub_distrib, ← Finset.mul_sum, sq]
  have h₁ : (g univ).derivative.eval z = -T * (g univ).eval z := first_log hn _
  change P = C A * g univ at hP
  rw [hP, derivative_C_mul, derivative_C_mul, eval_mul, eval_mul, eval_mul, h₁, h₂]
  unfold T
  constructor <;> ring

/-- The first reciprocal sum at a nonroot. -/
theorem first_moment {x : Fin m → ℂ} {A p : ℂ} {P : Polynomial ℂ}
    (hP : P = C A * ∏ i, (X-C (x i))) (hn : P.eval p ≠ 0) :
    ‖∑ i, (p-x i)⁻¹‖ * ‖P.eval p‖ = ‖P.derivative.eval p‖ := by
  have hr (i : Fin m) : x i-p ≠ 0 := by
    intro h
    apply hn
    simp only [hP, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [sub_eq_zero.mp h, sub_self]), mul_zero]
  have he (i : Fin m) : (p-x i)⁻¹ = -(x i-p)⁻¹ := by rw [neg_inv, neg_sub]
  simp_rw [he, sum_neg_distrib, (offset_log_derivatives hP hr).1, norm_mul]

private theorem shifted_derivatives {eps : Fin m → ℂ} {P : Polynomial ℂ}
    (hd : P.derivative = C ((m:ℂ)+1) * ∏ j, (X + (X-1)*C (eps j))) (z : ℂ) :
    P.derivative.eval z = ((m:ℂ)+1) * (∏ j, (z+(z-1)*eps j)) ∧
    P.derivative.derivative.eval z =
      ((m:ℂ)+1) * ∑ i, ((∏ j ∈ univ.erase i, (z+(z-1)*eps j)) * (1+eps i)) := by
  let f := fun j => X + (X-1)*C (eps j)
  have h : derivative (∏ j, f j) =
      ∑ i, ((∏ j ∈ univ.erase i, f j) * derivative (f i)) :=
    Polynomial.derivative_prod (s := (univ : Finset (Fin m)).val) (f := f)
  change P.derivative = C ((m:ℂ)+1) * ∏ j, f j at hd
  rw [hd, derivative_C_mul, h]
  simp only [f, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_add, eval_one, eval_finset_sum,
    map_add, map_sub, derivative_X, derivative_mul, derivative_C, derivative_one, mul_zero, add_zero,
    one_mul, sub_zero, and_self]

/-- AM–GM on every product with one omitted factor. The derivative
of each removed factor has modulus at most 1/R. -/
private theorem omitted_bound (hm : 6 ≤ m) {eps f : Fin m → ℂ} {R L : ℝ}
    (hR : 9/10 ≤ R) (hE : ∀ j, ‖1+eps j‖ ≤ 1/R)
    (hL : ∑ j, ‖f j‖^2 ≤ (m:ℝ)*L) :
    (9/10 * ‖∑ i, ((∏ j ∈ univ.erase i, f j) * (1+eps i))‖)^2 ≤
      (m:ℝ)^2 * ((m:ℝ)*L/((m:ℝ)-1))^(m-1) := by
  let B := (m:ℝ)*L/((m:ℝ)-1)
  have hm' : 6 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : 0 ≤ B := div_nonneg
    ((sum_nonneg (fun i _ => sq_nonneg ‖f i‖)).trans hL) (by linarith)
  have hg (i : Fin m) :
      9/10 * ‖(∏ j ∈ univ.erase i, f j) * (1+eps i)‖ ≤ Real.sqrt (B^(m-1)) := by
    have hl : ∑ j ∈ univ.erase i, ‖f j‖^2 ≤ (m:ℝ)*L :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun j _ _ => sq_nonneg ‖f j‖)).trans hL
    have hc : (univ.erase i).card = m-1 := by simp
    have hg := product_amgm (s := univ.erase i) (by rw [hc]; omega) f hl
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one] at hg
    have hr : 9/10 * ‖1+eps i‖ ≤ 1 := by
      calc
        _ ≤ R * (1/R) := mul_le_mul hR (hE i) (norm_nonneg _) (by linarith)
        _ = 1 := mul_one_div_cancel (by linarith)
    rw [norm_mul, mul_left_comm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans
      (Real.le_sqrt_of_sq_le hg)
  have hi : 9/10 * ‖∑ i, ((∏ j ∈ univ.erase i, f j) * (1+eps i))‖ ≤
      (m:ℝ) * Real.sqrt (B^(m-1)) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 9/10)).trans ?_
    rw [Finset.mul_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => hg j)
  have ht := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow (m:ℝ), Real.sq_sqrt (pow_nonneg hb _)] at ht
  exact ht

/-- Reciprocal moment bounds at the offset. Products with one removed
factor contribute the linear term v in the second moment estimate. -/
theorem offset_moment_bounds (hm : 6 ≤ m) {x : Fin (m+1) → ℂ} {eps : Fin m → ℂ}
    {A p : ℂ} {P : Polynomial ℂ} {R L : ℝ}
    (hP : P = C A * ∏ i, (X-C (x i)))
    (hd : P.derivative = C ((m:ℂ)+1) * ∏ j, (X + (X-1)*C (eps j)))
    (hR : 9/10 ≤ R) (hE : ∀ j, ‖1+eps j‖ ≤ 1/R)
    (hL : ∑ j, ‖p+(p-1)*eps j‖^2 ≤ (m:ℝ)*L)
    (hB : 93/100 ≤ ‖P.eval p‖) (hn : ∀ i, x i-p ≠ 0) :
    ∃ u v : ℝ, (93/100*u)^2 ≤ L ^ m ∧
      (837/1000*v)^2 ≤ (m:ℝ)^2 * ((m:ℝ)*L/((m:ℝ)-1))^(m-1) ∧
      ‖∑ i, (x i-p)⁻¹‖ ≤ ((m:ℝ)+1)*u ∧
      ‖∑ i, ((x i-p)⁻¹)^2‖ ≤ ((m:ℝ)+1)*(((m:ℝ)+1)*u^2 + v) := by
  let f := fun j => p+(p-1)*eps j
  let W := ∏ j, f j
  let V := ∑ i, ((∏ j ∈ univ.erase i, f j) * (1+eps i))
  let u := ‖W‖ / (93/100)
  let v := ‖V‖ / (93/100)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw : ‖W‖^2 ≤ L^m := by
    have ht := product_amgm (s := univ) (by simp; omega) f hL
    rw [card_univ, Fintype.card_fin, mul_div_cancel_left₀ _ hp.ne'] at ht
    exact ht
  have hv : (9/10 * ‖V‖)^2 ≤ (m:ℝ)^2 * ((m:ℝ)*L/((m:ℝ)-1))^(m-1) :=
    omitted_bound hm hR hE (f := f) hL
  obtain ⟨h₁,h₂⟩ := offset_log_derivatives hP hn
  obtain ⟨g₁,g₂⟩ := shifted_derivatives hd p
  have hq : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  have hfirst : ‖∑ i, (x i-p)⁻¹‖ ≤ ((m:ℝ)+1)*u := by
    have ht := congrArg norm (h₁.symm.trans g₁)
    rw [norm_mul, norm_neg, norm_mul, hq] at ht
    refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < 93/100)
    rw [mul_assoc, show u * (93/100) = ‖W‖ by unfold u; ring]
    exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq ht
  have hsecond : ‖(∑ i, (x i-p)⁻¹)^2 - ∑ i, ((x i-p)⁻¹)^2‖ ≤ ((m:ℝ)+1)*v := by
    have ht := congrArg norm (h₂.symm.trans g₂)
    rw [norm_mul, norm_mul, hq] at ht
    refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < 93/100)
    rw [mul_assoc, show v * (93/100) = ‖V‖ by unfold v; ring]
    exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq ht
  refine ⟨u, v, ?_, ?_, hfirst, ?_⟩
  · rw [show 93/100 * u = ‖W‖ by unfold u; ring]
    exact hw
  · rw [show 837/1000*v = 9/10 * ‖V‖ by unfold v; ring]
    exact hv
  · have ht := norm_sub_norm_le (∑ i, ((x i-p)⁻¹)^2) ((∑ i, (x i-p)⁻¹)^2)
    rw [norm_sub_rev, norm_pow] at ht
    linarith only [ht, hsecond, pow_le_pow_left₀ (norm_nonneg _) hfirst 2]

/-- All prospective centers outside the inner disk have mean distance
strictly greater than R. The two radius assumptions correspond to the
larger radius for root exclusion and the smaller radius for centers. -/
theorem exclude_offset (hm : 6 ≤ m) {x : Fin (m+1) → ℂ} {eps : Fin m → ℂ}
    {A z : ℂ} {P : Polynomial ℂ} {l R : ℝ}
    (hP : P = C A * ∏ i, (X-C (x i)))
    (hd : P.derivative = C ((m:ℂ)+1) * ∏ j, (X + (X-1)*C (eps j)))
    (hR : 9/10 ≤ R) (hE : ∀ j, ‖1+eps j‖ ≤ 1/R)
    (hL : ∑ j, ‖(l:ℂ)+((l:ℂ)-1)*eps j‖^2 ≤ (m:ℝ)*momentL m)
    (hB : 93/100 ≤ ‖P.eval (l:ℂ)‖)
    (hl : 0 ≤ l) (hu : l ≤ momentL m) (hz : ‖z‖ ≤ 1)
    (hX : ∀ i, momentK m*R ≤ ‖x i-(l:ℂ)‖)
    (hZ : (momentZ m:ℝ)/1000 * (momentK m*R) ≤ ‖z-(l:ℂ)‖) :
    ((m:ℝ)+1)*R < ∑ i, ‖x i-z‖ := by
  have hk : 0 < momentK m := by unfold momentK; split_ifs <;> norm_num
  have hq : 0 < (momentZ m:ℝ)/1000 := by unfold momentZ; split_ifs <;> norm_num
  have hr : 0 < R := by linarith
  have hp := mul_pos hk hr
  have hn (i : Fin (m+1)) : x i-(l:ℂ) ≠ 0 := norm_pos_iff.mp (hp.trans_le (hX i))
  obtain ⟨u,v,hu',hv',h₁,h₂⟩ := offset_moment_bounds hm hP hd hR hE hL hB hn
  let Z := ‖z-(l:ℂ)‖/(momentK m*R)
  have hlow : (momentZ m:ℝ)/1000 ≤ Z := (le_div_iff₀ hp).mpr hZ
  have hpos : 0 < Z := hq.trans_le hlow
  have he : Z*(momentK m*R) = ‖z-(l:ℂ)‖ := div_mul_cancel₀ _ hp.ne'
  let t := (z-(l:ℂ))/(Z:ℂ)
  have ht : ‖t‖ = momentK m*R := by
    unfold t
    rw [norm_div, Complex.norm_of_nonneg hpos.le, ← he,
      mul_div_cancel_left₀ _ hpos.ne']
  have hx (i : Fin (m+1)) : ‖t‖ ≤ ‖x i-(l:ℂ)‖ := ht.trans_le (hX i)
  have hd' : Z*‖t‖ ≤ 1+momentL m := by
    rw [ht, he]
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rwa [Complex.norm_of_nonneg hl]
  have hc : (l:ℂ) + (Z:ℂ)*t = z := by
    have hne : (Z:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    unfold t
    rw [mul_div_cancel₀ _ hne, add_sub_cancel]
  have hh := exclude_center_all_degrees hm hR ht hx hlow hd' hu' hv' h₁ h₂
  rw [hc] at hh
  exact hh

end
end Borcea.BoxCheck
