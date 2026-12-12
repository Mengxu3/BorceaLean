import Borcea.Parts
import Borcea.Centering

/-!
# A pointwise resolvent disk by Cauchy–Schwarz

For v = q/(1-xq), the relation v = q(1+xv) controls the centered
second moments. The disk is stated with denominators cleared so it
can be used directly for interval bounds, including the case |μ| = 1.
-/

open scoped BigOperators
namespace Borcea
noncomputable section
variable {m : ℕ} {q v : Fin m → ℂ} {μ V : ℂ} {x : ℝ}

private theorem scatter_eq (q : Fin m → ℂ) (μ : ℂ) (hs : ∑ i, q i = (m:ℂ)*μ) :
    ∑ i, ‖q i - μ‖^2 = (∑ i, ‖q i‖^2) - (m:ℝ)*‖μ‖^2 := by
  have h := centered_norm_shift12 (fun i => q i - μ) μ (mean_centered_sum12 q μ hs)
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem scatter_bound (hq : ∀ i, ‖q i‖ ≤ 1) (hs : ∑ i, q i = (m:ℂ)*μ) :
    ∑ i, ‖q i - μ‖^2 ≤ (m:ℝ)*(1-‖μ‖^2) := by
  rw [scatter_eq q μ hs, mul_sub, mul_one]
  gcongr
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hq i) 2
    _ = _ := by simp

private theorem resolvent_scatter_bound (hq : ∀ i, ‖q i‖ ≤ 1)
    (hv : ∀ i, v i = q i * (1+(x:ℂ)*v i)) (ht : ∑ i, v i = (m:ℂ)*V) :
    (1-x^2)*(∑ i, ‖v i - V‖^2) ≤ (m:ℝ)*(1+2*x*V.re-(1-x^2)*‖V‖^2) := by
  have h (i : Fin m) : (1-x^2)*‖v i‖^2 ≤ 1+2*x*(v i).re := by
    have h1 : ‖v i‖ ≤ ‖1+(x:ℂ)*v i‖ := by
      conv_lhs => rw [hv i, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hq i)
    have e : ‖1+(x:ℂ)*v i‖^2 = 1+2*x*(v i).re+x^2*‖v i‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    have hh := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [e] at hh
    linarith
  have hr : (∑ i, (v i).re) = (m:ℝ)*V.re := by simpa using congrArg Complex.re ht
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  rw [scatter_eq v V ht]
  linarith

private theorem covariance (hs : ∑ i, q i = (m:ℂ)*μ)
    (hv : ∀ i, v i = q i * (1+(x:ℂ)*v i)) (ht : ∑ i, v i = (m:ℂ)*V) :
    (m:ℂ)*(V-μ*(1+(x:ℂ)*V)) = (x:ℂ)*∑ i, (q i-μ)*(v i-V) := by
  have h (i : Fin m) : (x:ℂ)*((q i-μ)*(v i-V)) =
      v i - q i - (x:ℂ)*V*q i - (x:ℂ)*μ*v i + (x:ℂ)*μ*V := by
    linear_combination -(hv i)
  rw [Finset.mul_sum]
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
private theorem complete_disk (μ V : ℂ) (x : ℝ) :
    let B : ℝ := (1-x^2)*(1-2*x*μ.re+x^2)
    let r : ℝ := x*(1-‖μ‖^2)
    ‖(B:ℂ)*V - ((1-(x:ℂ)^2)*(μ-(x:ℂ))+(r:ℂ))‖^2 - r^2 =
      B*((1-x^2)*‖V-μ*(1+(x:ℂ)*V)‖^2 -
        x^2*(1-‖μ‖^2)*(1+2*x*V.re-(1-x^2)*‖V‖^2)) := by
  dsimp only
  simp only [pow_two (x:ℂ)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/- Pointwise Schur disk. The right hand side is the radius times
the positive common denominator. -/
set_option maxHeartbeats 600000 in
theorem resolvent_disk (hm : 0 < m) (hx : 0 ≤ x) (hx' : x < 1)
    (hq : ∀ i, ‖q i‖ ≤ 1) (hs : ∑ i, q i = (m:ℂ)*μ)
    (hv : ∀ i, v i = q i * (1+(x:ℂ)*v i)) (ht : ∑ i, v i = (m:ℂ)*V) :
    let B : ℝ := (1-x^2)*(1-2*x*μ.re+x^2)
    let r : ℝ := x*(1-‖μ‖^2)
    ‖(B:ℂ)*V - ((1-(x:ℂ)^2)*(μ-(x:ℂ))+(r:ℂ))‖ ≤ r := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : 0 < 1-x^2 := by nlinarith
  have hsq := scatter_bound hq hs
  have hτ : 0 ≤ 1-‖μ‖^2 :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hsq) hm'
  have hu : ‖μ‖ ≤ 1 := by nlinarith [norm_nonneg μ]
  have hb : 0 < 1-2*x*μ.re+x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (μ.re_le_norm.trans hu) hx, sq_pos_of_pos (sub_pos.mpr hx')]
  have hcv := norm_sum_le (Finset.univ : Finset (Fin m)) (fun i => (q i-μ)*(v i-V))
  simp_rw [norm_mul] at hcv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i => ‖q i-μ‖) (fun i => ‖v i-V‖)
  have hmid := (pow_le_pow_left₀ (norm_nonneg _) hcv 2).trans hcs
  have hmain : (1-x^2)*‖V-μ*(1+(x:ℂ)*V)‖^2 ≤
      x^2*(1-‖μ‖^2)*(1+2*x*V.re-(1-x^2)*‖V‖^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
    calc
      _ = (1-x^2)*‖(m:ℂ)*(V-μ*(1+(x:ℂ)*V))‖^2 := by rw [norm_mul, Complex.norm_natCast]; ring
      _ = (1-x^2)*x^2*‖∑ i, (q i-μ)*(v i-V)‖^2 := by
        rw [covariance hs hv ht, norm_mul, Complex.norm_of_nonneg hx]; ring
      _ ≤ (1-x^2)*x^2*((m:ℝ)*(1-‖μ‖^2)*(∑ i, ‖v i-V‖^2)) :=
        mul_le_mul_of_nonneg_left (hmid.trans (mul_le_mul_of_nonneg_right hsq
          (by positivity))) (by positivity)
      _ = x^2*((m:ℝ)*(1-‖μ‖^2))*((1-x^2)*(∑ i, ‖v i-V‖^2)) := by ring
      _ ≤ x^2*((m:ℝ)*(1-‖μ‖^2))*((m:ℝ)*(1+2*x*V.re-(1-x^2)*‖V‖^2)) :=
        mul_le_mul_of_nonneg_left (resolvent_scatter_bound hq hv ht) (by positivity)
      _ = _ := by ring
  have h := complete_disk μ V x
  dsimp only at h ⊢
  apply le_of_sq_le_sq _ (by positivity)
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos hh hb).le (sub_nonpos.mpr hmain)))

end
end Borcea
