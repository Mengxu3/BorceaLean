import Borcea.AffineSound
import Borcea.AffineData

/-! # Endpoint bounds on a box of radii, degrees and means -/

namespace Borcea.Affine
noncomputable section
variable {m : ℕ} {r : Row}

theorem Certified.sound (c : Certified) : Sound c.row := by
  obtain ⟨p,q,h⟩ := c.ok
  exact Row.check_sound h

theorem Sound.ratio_degree (h : Sound r) (hn : r.n ≤ m+1) :
    ((m:ℝ)+1)*read r.X*(read r.H-(read r.H)⁻¹) ≤ (m:ℝ)*Real.log (read r.H) := by
  have hr : (2:ℝ) ≤ r.n := by exact_mod_cast h.degree
  have hm : (r.n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hn
  have hl := Real.log_nonneg (show 1 ≤ read r.H by linarith [h.scale])
  apply le_of_mul_le_mul_left _ (show 0 < (r.n:ℝ) by linarith)
  linarith only [mul_le_mul_of_nonneg_left h.ratio (show 0 ≤ (m:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hm hl]

theorem Sound.x_le (h : Sound r) : read r.x ≤ read r.X :=
  le_of_sq_le_sq (by linarith only [h.norm, sq_nonneg (read r.y)]) (read_nonneg _)

private theorem reflect {z x y X C t L u v : ℝ}
    (h : DoubleSupport z x y X C t L u v) :
    DoubleSupport z x (-y) X C t L u (-v) := by
  intro R d f hR hdf
  have hh := h R d (-f) hR (by rwa [neg_sq])
  simpa only [neg_sq, mul_neg, neg_mul] using hh

def Row.rate (r : Row) (a l j : ℝ) : ℝ :=
  read r.t+(read r.L-2)-read r.x*(a-l)-read r.y*j

def Row.exponent (r : Row) (n a l j : ℝ) : ℝ :=
  n*r.rate a l j - (read r.t-read r.x)*a - (read r.L-2) - (read r.u-1)

theorem Sound.product (h : Sound r) (d : Residual m) (hn : r.n ≤ m+1)
    (hB : d.a ≤ read r.B) {z : ℝ} (hz : read r.z₀ ≤ z) (hz' : z ≤ read r.z₁) :
    endpointPi9 d.a d.w * (∏ i, ‖(z:ℂ)-d.y i‖) ≤
      Real.exp (r.exponent ((m:ℝ)+1) d.a (primitiveMean d.a d.w).re
        |(primitiveMean d.a d.w).im|) := by
  have hx := h.x_le
  have hX := read_nonneg r.X
  have hc : read r.X*d.a - read r.x*d.a/2 ≤ r.cost := by
    unfold Row.cost
    linarith only [mul_nonneg (sub_nonneg.mpr hB)
      (show 0 ≤ read r.X-read r.x/2 by linarith), mul_nonneg hX (sub_nonneg.mpr h.dBound)]
  have hc' : r.cost ≤ 3*read r.H*read r.X/2-read r.X*d.a-read r.x*d.a/2 := by
    unfold Row.cost
    linarith only [mul_nonneg (sub_nonneg.mpr hB)
      (show 0 ≤ read r.X+read r.x/2 from add_nonneg hX (by have := read_nonneg r.x; positivity))]
  have hs := h.interval z hz hz'
  unfold Row.support at hs
  unfold Row.exponent Row.rate
  rcases le_total 0 (primitiveMean d.a d.w).im with hi|hi
  · rw [abs_of_nonneg hi]
    exact (d.translated_other h.scale hX h.norm hc hc' (h.ratio_degree hn) hs).trans_eq
      (congrArg Real.exp (by ring))
  · rw [abs_of_nonpos hi]
    have hnorm : (read r.x)^2+(-read r.y)^2 ≤ (read r.X)^2 := by
      rw [neg_sq]; exact h.norm
    exact (d.translated_other h.scale hX hnorm hc hc' (h.ratio_degree hn) (reflect hs)).trans_eq
      (congrArg Real.exp (by ring))

theorem Sound.box (h : Sound r) (d : Residual m) (hn : r.n ≤ m+1)
    (hB : d.a ≤ read r.B) {z : ℝ} (hz : read r.z₀ ≤ z) (hz' : z ≤ read r.z₁)
    {N A₀ l j : ℝ} (ha : A₀ ≤ d.a) (hl : (primitiveMean d.a d.w).re ≤ l)
    (hj : j ≤ |(primitiveMean d.a d.w).im|)
    (hN : ((m:ℝ)+1)*r.rate A₀ l j ≤ N*r.rate A₀ l j) :
    endpointPi9 d.a d.w * (∏ i, ‖(z:ℂ)-d.y i‖) ≤ Real.exp (r.exponent N A₀ l j) := by
  have hr : r.rate d.a (primitiveMean d.a d.w).re |(primitiveMean d.a d.w).im| ≤
      r.rate A₀ l j := by
    unfold Row.rate
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub ha hl) (read_nonneg r.x),
      mul_le_mul_of_nonneg_left hj (read_nonneg r.y)]
  refine (h.product d hn hB hz hz').trans (Real.exp_le_exp.mpr ?_)
  unfold Row.exponent
  linarith only [hN, mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (h.x_le.trans h.slope))]


theorem Sound.box_endpoint (h : Sound r) (d : Residual m) (hn : r.n ≤ m+1)
    (hB : d.a ≤ read r.B) {z : ℝ} (hz : read r.z₀ ≤ z) (hz' : z ≤ read r.z₁)
    (hz'' : z ≤ d.a) {N A₀ A₁ l j : ℝ} (ha : A₀ ≤ d.a) (ha' : d.a ≤ A₁)
    (hl : (primitiveMean d.a d.w).re ≤ l) (hj : j ≤ |(primitiveMean d.a d.w).im|)
    (hN : ((m:ℝ)+1)*r.rate A₀ l j ≤ N*r.rate A₀ l j) :
    endpointPi9 d.a d.w * ‖(targetPolynomial (d.a:ℂ) d.y).eval (z:ℂ)‖ ≤
      (A₁-z)*Real.exp (r.exponent N A₀ l j) := by
  rw [target_eval_product9, norm_mul, norm_prod, norm_sub_rev (z:ℂ),
    ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hz''), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h.box d hn hB hz hz' ha hl hj hN)
    (sub_nonneg.mpr hz'')).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_sub ha' le_rfl) (Real.exp_pos _).le

theorem Sound.box_derivative (h : Sound r) (d : Residual m) (hn : r.n ≤ m+1)
    (hB : d.a ≤ read r.B) (hz : read r.z₀ ≤ d.a) (hz' : d.a ≤ read r.z₁)
    {N A₀ l j : ℝ} (ha : A₀ ≤ d.a)
    (hl : (primitiveMean d.a d.w).re ≤ l) (hj : j ≤ |(primitiveMean d.a d.w).im|)
    (hN : ((m:ℝ)+1)*r.rate A₀ l j ≤ N*r.rate A₀ l j) :
    Real.log ((m:ℝ)+1) ≤ r.exponent N A₀ l j := by
  have hp : 0 < ∏ j, ‖(d.a:ℂ)-d.w j‖ :=
    Finset.prod_pos fun j _ => zero_lt_one.trans_le (d.closed j)
  have he := h.box d hn hB hz hz' ha hl hj hN
  rw [endpointPi_eq_inv9, ← critical_product_identity _ _ _ d.factors,
    mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one] at he
  exact (Real.log_le_iff_le_exp (by positivity)).mpr he

end
end Borcea.Affine
