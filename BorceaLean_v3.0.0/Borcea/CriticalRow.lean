import Borcea.Primitive

/-!
# Bounds on individual critical factors

A critical row is a single affine exponential estimate for a factor of
the product. Working with the exponential allows the factor to vanish.
The proof reduces the estimate on the punctured disk to two tests per
radius, on a compact interval.
-/

namespace Borcea
noncomputable section

structure CriticalRow (A y U C V : ℝ) : Prop where
  nonneg : 0 ≤ V
  factor : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ 1 →
    ‖1 - (y : ℂ) * q‖ ≤ Real.exp (C - V + U * q.re + V * ‖(A : ℂ) - q⁻¹‖)

namespace CriticalRow

variable {A y U C V a R x s W B : ℝ}

theorem zero (A : ℝ) (hC : 0 ≤ C) : CriticalRow A 0 0 C 0 := by
  refine ⟨le_rfl, fun q _ _ => ?_⟩
  simpa using Real.one_le_exp hC

/-- Average the scalar estimates. Moving the reference from A to a
costs at most V times the displacement per factor. -/
theorem product (h : CriticalRow A y U C V) {m : ℕ} (hm : 0 < m) {w : Fin m → ℂ}
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    ‖endpointF9 a w y‖ ≤ Real.exp ((m : ℝ) * (C + U * (primitiveMean a w).re +
      V * |a - A|)) := by
  have hf (j : Fin m) : ‖1 - (y : ℂ) * reciprocal8 a w j‖ ≤
      Real.exp (C - V + U * (reciprocal8 a w j).re + V * (|a - A| + ‖w j‖)) := by
    refine (h.factor (reciprocal8 a w j) (inv_ne_zero (primitive_difference_ne hd j))
      (primitive_reciprocal_le hd j)).trans ?_
    apply Real.exp_le_exp.mpr
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ h.nonneg
    rw [reciprocal8, inv_inv, show (A : ℂ) - (a - w j) = (↑(A - a) : ℂ) + w j by
      push_cast; ring]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm A a] using
      norm_add_le (↑(A - a) : ℂ) (w j)
  rw [endpointF9, norm_prod]
  refine (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hf j)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have he : (∑ j, (reciprocal8 a w j).re) = (primitiveMean a w).re * (m : ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
      div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hw h.nonneg]

/-- The endpoint conditions after clearing denominators.
At R = A-1 either test of the upper endpoint is valid. -/
def Endpoints (A y R W B : ℝ) : Prop :=
  0 ≤ W * (A + R)^2 + B * (A + R) - y^2 ∧
  ((R ≤ A - 1 ∧ 0 ≤ W * (A - R)^2 + B * (A - R) - y^2) ∨
    (A - 1 ≤ R ∧ 0 ≤ 2*A*(W-y^2) + B * (1 + A^2 - R^2)))

theorem Endpoints.affine (he : Endpoints A y R W B) (ha : 0 < A)
    (hr : 0 ≤ R) (hx : 2*A*x = 1 + (A^2 - R^2)*s)
    (hl : 1 ≤ (A + R)^2 * s) (hu : R ≤ A - 1 → (A - R)^2 * s ≤ 1) (hs : s ≤ 1) :
    0 ≤ W + B*x - y^2*s := by
  let b := B*(A^2-R^2) - 2*A*y^2
  have h := he.1
  rcases le_total 0 b with hb|hb
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2*A*(A+R)^2 by positivity)
    have hb' := mul_nonneg hb (sub_nonneg.mpr hl)
    unfold b at hb'
    linear_combination 2*A*h + hb' - B*(A+R)^2*hx
  rcases he.2 with ⟨hr', h'⟩|⟨_, h'⟩
  · have hp : 0 < A-R := by linarith
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*A*(A-R)^2 by positivity)
    have hb' := mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr (hu hr'))
    unfold b at hb'
    linear_combination 2*A*h' + hb' - B*(A-R)^2*hx
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2*A by positivity)
    have hb' := mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr hs)
    unfold b at hb'
    linear_combination h' + hb' - B*hx


/-- A tangent at any positive T, using any certified upper bound L on
log T, may be chosen afresh at every radius. -/
def Test (A y U C V R : ℝ) : Prop :=
  ∃ T L : ℝ, 0 < T ∧ Real.log T ≤ L ∧
    Endpoints A y R (2*T*(C-V+V*R)+T*(1-L)-1) (2*T*U+2*y)

theorem Test.bound (ht : Test A y U C V R) (ha : 0 < A)
    (hr : 0 ≤ R) (hx : 2*A*x = 1 + (A^2 - R^2)*s)
    (hl : 1 ≤ (A + R)^2 * s) (hu : R ≤ A - 1 → (A - R)^2 * s ≤ 1) (hs : s ≤ 1) :
    1 - 2*y*x + y^2*s ≤ Real.exp (C - V + U*x + V*R) ^ 2 := by
  obtain ⟨T, L, hp, hlog, he⟩ := ht
  have hi := he.affine ha hr hx hl hu hs
  let z := C - V + U*x + V*R
  calc
    _ ≤ T*((z+z-Real.log T)+1) := by
      unfold z
      linarith [mul_le_mul_of_nonneg_left hlog hp.le]
    _ ≤ T * Real.exp (z + z - Real.log T) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le
    _ = Real.exp z ^ 2 := by
      rw [Real.exp_sub, Real.exp_log hp, mul_div_cancel₀ _ hp.ne', Real.exp_add, sq]

private theorem norm_sq (y : ℝ) (q : ℂ) :
    ‖1 - (y : ℂ) * q‖ ^ 2 = 1 - 2*y*q.re + y^2 * ‖q‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

/-- Geometry of the critical radius. -/
private theorem radius (ha : 0 < A) (q : ℂ) (hq : q ≠ 0) (hs : ‖q‖ ≤ 1)
    (hR : R = ‖(A : ℂ) - q⁻¹‖) :
    1-A ≤ R ∧ 2*A*q.re = 1 + (A^2-R^2)*‖q‖^2 ∧
    1 ≤ (A+R)^2*‖q‖^2 ∧ (R ≤ A-1 → (A-R)^2*‖q‖^2 ≤ 1) := by
  have hp := norm_pos_iff.mpr hq
  have hl := norm_sub_norm_le (A : ℂ) q⁻¹
  rw [← hR, Complex.norm_of_nonneg ha.le, norm_inv] at hl
  have hu := norm_sub_norm_le q⁻¹ (A : ℂ)
  rw [norm_sub_rev, ← hR, Complex.norm_of_nonneg ha.le, norm_inv] at hu
  have he : ‖1 - (A : ℂ) * q‖ ^ 2 = R^2 * ‖q‖^2 := by
    rw [hR, ← mul_pow, ← norm_mul, sub_mul, inv_mul_cancel₀ hq, norm_sub_rev]
  rw [norm_sq] at he
  refine ⟨by linarith [one_le_inv₀ hp |>.mpr hs], by linarith, ?_, ?_⟩
  · have h : 1 ≤ (A+R)*‖q‖ := by
      rw [← div_le_iff₀ hp, one_div]
      linarith
    rw [← mul_pow]
    nlinarith
  · intro hr
    have h : (A-R)*‖q‖ ≤ 1 := by
      rw [← le_div_iff₀ hp, one_div]
      linarith
    have hr' : 0 ≤ A-R := by linarith
    rw [← mul_pow]
    nlinarith [mul_nonneg hr' hp.le]

/-- Reduction from all nonzero q in the closed disk to a compact real
interval. Outside this interval, replacing the squared modulus by one
leaves the real part unchanged and can only decrease the radius. -/
theorem of_test (ha : 0 < A) (hv : 0 ≤ V)
    (h : ∀ R : ℝ, max 0 (1-A) ≤ R → R ≤ A+1 → Test A y U C V R) :
    CriticalRow A y U C V := by
  refine ⟨hv, fun q hq hs => ?_⟩
  let R := ‖(A : ℂ) - q⁻¹‖
  have hs' : ‖q‖^2 ≤ 1 := by nlinarith [norm_nonneg q]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [norm_sq]
  rcases le_total R (A+1) with hr | hr
  · have hr' : 0 ≤ R := norm_nonneg _
    obtain ⟨hr0,hx,hl,hu⟩ := radius ha q hq hs (show R = _ from rfl)
    exact (h R (max_le hr' hr0) hr).bound ha hr' hx hl hu hs'
  have hrq := (Complex.abs_re_le_norm q).trans hs
  obtain ⟨hrq₁,hrq₂⟩ := abs_le.mp hrq
  let r := Real.sqrt (1+A^2-2*A*q.re)
  have hn : (1-A)^2 ≤ 1+A^2-2*A*q.re := by nlinarith
  have hsq : r^2 = 1+A^2-2*A*q.re := Real.sq_sqrt ((sq_nonneg _).trans hn)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have hl : max 0 (1-A) ≤ r := max_le hr' (by nlinarith)
  have hu : r ≤ A+1 := by nlinarith
  calc
    _ ≤ 1 - 2*y*q.re + y^2*1 := by
      gcongr
    _ ≤ Real.exp (C - V + U*q.re + V*r)^2 := by
      apply (h r hl hu).bound ha hr' (by linarith) _ _ le_rfl
      · nlinarith [(max_le_iff.mp hl).2]
      · intro hh
        have hr0 : A-1 ≤ r := by nlinarith
        rw [le_antisymm hh hr0]
        linarith
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left
        (hu.trans hr) hv) _)

end CriticalRow
end
end Borcea
