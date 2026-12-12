import Borcea.CentralRatio
import Borcea.CriticalRow
import Borcea.Radial

/-! # Bounds from the nodes to continuous intervals

At any positive radius where the logarithm is inconvenient, the
exponential inequalities below accommodate a vanishing factor.
-/

namespace Borcea
noncomputable section

private theorem shift_factor {q : ℂ} (hq : ‖q‖ ≤ 1) {x y δ : ℝ} (h : |y-x| ≤ δ) :
    ‖1-(y:ℂ)*q‖ ≤ ‖1-(x:ℂ)*q‖ + δ := by
  rw [show 1-(y:ℂ)*q = 1-(x:ℂ)*q-((y-x:ℝ):ℂ)*q by push_cast; ring]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans h

theorem CriticalRow.shift {A x y U C V δ : ℝ} (h : CriticalRow A x U C V)
    (hδ : |y-x| ≤ δ) : CriticalRow A y U (C + δ*Real.exp (V+|U|-C)) V := by
  refine ⟨h.nonneg, fun q hq hq' => ?_⟩
  let B := C-V+U*q.re+V*‖(A:ℂ)-q⁻¹‖
  have hu : -|U| ≤ U*q.re := by
    have ha : |U*q.re| ≤ |U| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm q).trans hq')
    exact (abs_le.mp ha).1
  have he : 1 ≤ Real.exp B * Real.exp (V+|U|-C) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    dsimp [B]
    linarith only [hu,mul_nonneg h.nonneg (norm_nonneg ((A:ℂ)-q⁻¹))]
  refine ((shift_factor hq' hδ).trans (add_le_add (h.factor q hq hq') le_rfl)).trans ?_
  rw [show C+δ*Real.exp (V+|U|-C)-V+U*q.re+V*‖(A:ℂ)-q⁻¹‖ =
      B+δ*Real.exp (V+|U|-C) by dsimp [B]; ring, Real.exp_add B]
  change Real.exp B + δ ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos B).le)
  linarith only [mul_le_mul_of_nonneg_left he ((abs_nonneg _).trans hδ)]

namespace Central
variable {m : ℕ} (r : Residual m) {x y z δ : ℝ}

def Bound (r : Residual m) (x G : ℝ) : Prop :=
  ‖endpointF9 r.a r.w x‖ ≤ Real.exp (-(m:ℝ)*G)

theorem Bound.weaken {r : Residual m} {G H : ℝ} (h : Bound r x G) (hle : H ≤ G) :
    Bound r x H :=
  h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (by simp)))

theorem Bound.max {r : Residual m} {G H : ℝ} (h : Bound r x G) (h' : Bound r x H) :
    Bound r x (max G H) := by
  rcases le_total G H with he|he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

theorem Bound.le_g {r : Residual m} {G : ℝ} (h : Bound r x G) (hx : 0 ≤ x) (hx' : x < 1) :
    G ≤ g r x := (g_bound r hx hx').mp h

theorem past_end (h : |x-r.a| ≤ δ) : Bound r x (-δ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  let f := fun j => ‖1-(x:ℂ)*reciprocal8 r.a r.w j‖
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    shift_factor (primitive_reciprocal_le r.closed j) h)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have he : (∑ j, f j)/(m:ℝ) ≤ Real.exp δ := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hm]
    dsimp only [f]
    linarith only [hs, primitive_factor_sum r.closed r.sum_norm]
  unfold Bound
  rw [endpointF9, norm_prod, neg_mul_neg, Real.exp_nat_mul]
  exact (amgm_fin_pow r.positive_degree f (fun _ => norm_nonneg _)).trans
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hm.le) he _)

theorem row {A U C V l D : ℝ} (hr : CriticalRow A x U C V) (h : |y-x| ≤ δ)
    (hl : U*(primitiveMean r.a r.w).re ≤ U*l) (hD : |r.a-A| ≤ D) :
    Bound r y (-C-U*l-V*D-δ*Real.exp (V+|U|-C)) := by
  refine ((hr.shift h).product r.positive_degree r.closed r.sum_norm).trans
    (Real.exp_le_exp.mpr ?_)
  rw [neg_mul]
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl, mul_le_mul_of_nonneg_left hD hr.nonneg])
    (Nat.cast_nonneg _)

theorem node_ratio {G : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (h : Bound r y (G*y^2)) (hyp : 0 < y) : Bound r x ((G-(y-x)/(1-y))*x^2) := by
  apply (g_bound r hx (hxy.trans_lt hy)).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hyp)
  have hh := mul_le_mul_of_nonneg_left (h.le_g hyp.le hy) (sq_nonneg x)
  have hc := right_ratio r hx hxy hy
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hh, hc]

theorem node_chord {G H : ℝ} (hl : Bound r x G) (hr : Bound r y H)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ y) (hy : y < 1) (hxy : x < y) :
    Bound r z (((y-z)*G+(z-x)*H)/(y-x)-(y-x)^2/(8*(1-y)^2)) := by
  exact (g_bound r (hx.trans hxz) (hz.trans_lt hy)).mpr
    (chord_lower r hxy hx hxz hz hy (hl.le_g hx (hxy.trans hy))
      (hr.le_g (hx.trans hxy.le) hy))

theorem node_ratio_chord {k : ℝ} (hl : Bound r x (k*x^2)) (hr : Bound r y (k*y^2))
    (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ y) (hy : y < 1) :
    Bound r z ((k-max 0 (1/(2*(1-y)^2)-k)*(y-x)^2/(4*x^2))*z^2) := by
  exact (g_bound r (hx.le.trans hxz) (hz.trans_lt hy)).mpr
    (chord_ratio r hx hxz hz hy (hl.le_g hx.le (hxz.trans_lt (hz.trans_lt hy)))
      (hr.le_g (hx.le.trans (hxz.trans hz)) hy))

end Central
end
end Borcea
