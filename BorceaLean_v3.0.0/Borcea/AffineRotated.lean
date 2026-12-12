import Borcea.AffineProduct

/-! # Rotated endpoint estimates

The rotated rows have no imaginary coefficient in their local coordinates.
The selection projects to a times the real part of the rotating unit vector.
-/

namespace Borcea.Affine
noncomputable section
open Translation
open scoped ComplexConjugate

variable {m : ℕ} {r : Row} {e : ℂ} {z x X C t L u : ℝ}

private theorem rotate_norm (he : ‖e‖ = 1) (z : ℝ) (w : ℂ) :
    ‖(z:ℂ)-conj e*w‖ = ‖(z:ℂ)*e-w‖ := by
  have hc : e*conj e = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, he, one_pow, Complex.ofReal_one]
  calc
    _ = ‖e*((z:ℂ)-conj e*w)‖ := by rw [norm_mul, he, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, hc, one_mul, mul_comm]

private theorem rotate_excess (he : ‖e‖ = 1) (w : ℂ) :
    excess x 0 X C (conj e*w) = excess (x*e.re) (x*e.im) X C w := by
  simp only [excess, norm_mul, Complex.norm_conj, he, one_mul, zero_mul, add_zero,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [show x*(e.re*w.re- -e.im*w.im) = x*e.re*w.re+x*e.im*w.im by ring]

private theorem rotate_support (d : Residual m) (he : ‖e‖ = 1)
    (hs : DoubleSupport z x 0 X C t L u 0) :
    (∏ i, ‖(z:ℂ)*e-d.y i‖) ≤
      Real.exp (t*((m:ℝ)+1-d.a) - ((x*e.re)*(∑ i, d.y i).re+(x*e.im)*(∑ i, d.y i).im) +
        m*L - u*e.re - ∑ i, excess (x*e.re) (x*e.im) X C (d.y i)) := by
  obtain ⟨v,hv,hb,hv'⟩ := d.directions
  have hn (w : ℂ) : ‖conj e*w‖ = ‖w‖ := by rw [norm_mul, Complex.norm_conj, he, one_mul]
  have hdir (i : Fin m) (hi : conj e*d.y i ≠ 0) :
      conj e*v i = unitDirection7 (conj e*d.y i) := by
    simp only [hv i (right_ne_zero_of_mul hi),unitDirection7,hn,mul_div_assoc]
  have hu := support_product (fun i => conj e*d.y i) (fun i => conj e*v i)
    hdir (fun i => (hn _).le.trans (hb i)) hs
  have hbudget : (∑ i, ‖d.y i‖) = (m:ℝ)+1-d.a := by
    have h := d.budget
    simp only [totalBudget, otherBudget, sub_zero, Complex.norm_of_nonneg d.pos.le] at h
    linarith
  simp_rw [rotate_norm he, rotate_excess he, hn, ← Finset.mul_sum, hv', hbudget] at hu
  refine hu.trans_eq (congrArg Real.exp ?_)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem rotate_selection (he : ‖e‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    ‖((a*e.re:ℝ):ℂ)*e-(a:ℂ)‖ = a*|e.im| := by
  rw [← rotate_norm he]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem Sound.rotated (h : Sound r) (d : Residual m) (hn : r.n ≤ m+1)
    (hB : d.a ≤ read r.B) (hH : 5*read r.B ≤ 3*read r.H) (hy : read r.y = 0)
    (hv : read r.v = 1) (he : ‖e‖ = 1) (hs : 0 ≤ e.re)
    (hz : read r.z₀ ≤ d.a*e.re) (hz' : d.a*e.re ≤ read r.z₁) :
    endpointPi9 d.a d.w * ‖(targetPolynomial (d.a:ℂ) d.y).eval ((↑(d.a*e.re:ℝ):ℂ)*e)‖ ≤
      d.a*|e.im| * Real.exp (read r.t*((m:ℝ)+1-d.a)+d.a*read r.x*e.re+
        m*(read r.L-2)-(read r.u-1)*e.re-
        ((m:ℝ)+1)*read r.x*((d.a-(primitiveMean d.a d.w).re)*e.re+(primitiveMean d.a d.w).im*e.im)) := by
  have hX := read_nonneg r.X
  have hx := read_nonneg r.x
  have hp := d.pos
  have hub : d.a*e.re ≤ read r.B := (mul_le_of_le_one_right hp.le
    ((Complex.re_le_norm _).trans he.le)).trans hB
  have hc : read r.X*d.a - read r.x*e.re*d.a/2 ≤ r.cost := by
    unfold Row.cost
    linarith only [mul_nonneg hX (sub_nonneg.mpr hH), mul_le_mul_of_nonneg_left hB hX,
      mul_le_mul_of_nonneg_right h.x_le (read_nonneg r.B), show 0 ≤ read r.x*e.re*d.a by positivity]
  have hc' : r.cost ≤ 3*read r.H*read r.X/2-read r.X*d.a-read r.x*e.re*d.a/2 := by
    unfold Row.cost
    linarith only [mul_le_mul_of_nonneg_left hB hX, mul_le_mul_of_nonneg_left hub hx]
  have hxy : (read r.x*e.re)^2+(read r.x*e.im)^2 ≤ (read r.X)^2 := by
    have hd : e.re^2+e.im^2=1 := by
      have hh := dot_self7 e
      rw [dot7,he] at hh
      linarith
    rw [mul_pow,mul_pow,← mul_add,hd,mul_one]
    exact pow_le_pow_left₀ hx h.x_le _
  have hsup := h.interval _ hz hz'
  unfold Row.support at hsup
  rw [hy,hv,sub_self] at hsup
  have hh := d.translated_of_sum h.scale hX hxy hc hc' (h.ratio_degree hn) (rotate_support d he hsup)
  rw [target_eval_product9, norm_mul, norm_prod, rotate_selection he hp.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh.trans_eq (congrArg Real.exp (by ring))) (by positivity)

end
end Borcea.Affine
