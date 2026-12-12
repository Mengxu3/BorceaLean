import Borcea.Radial

/-!
# A direct scale bound near a median

One family of affine upper bounds works on the entire interval
0 < a ≤ 9/25. Its radial coefficient is 1 − 5a²/3. In particular
no table of affine supports is needed to infer m a² > 4.
-/

namespace Borcea
noncomputable section

variable {a u t R d c : ℝ}

private theorem smallScale_log_tenth : Real.log (1/10) ≤ -2 := by
  have h : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  linarith [(Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)).mpr h]

private theorem smallScale_stationary (hu : 0 < u) (hu' : u ≤ 3/10)
    (ht : 0 < t) (ht' : t < 1) (he : t^2 + u^2 = t) :
    Real.log (t^2 + u^2) - 2*t ≤ -2 + 27/25*u^2 := by
  rw [he]
  rcases le_or_gt t (1/10) with h|h
  · linarith [Real.log_le_log ht h, smallScale_log_tenth, sq_nonneg u]
  have hl : 9/10 ≤ t := by
    by_contra! h'
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]
  have hlog := radial_log_remainder (x := t-1) (by linarith)
  rw [show 1 + (t-1) = t by ring] at hlog
  have hfrac : (t-1)^2/2 ≤ 3*(t-1)^2/(6+4*(t-1)) := by
    rw [le_div_iff₀ (by linarith : 0 < 6 + 4*(t-1))]
    linarith [mul_nonneg (sq_nonneg (t-1)) (sub_nonneg.mpr ht'.le)]
  linarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hl)]

/-- Optimize the one-variable majorant. The only possible interior
maximizers satisfy t(1−t) = u². -/
private theorem smallScale_pos (hu : 0 < u) (hu' : u ≤ 3/10) (ht : 0 ≤ t) :
    Real.log (t^2 + u^2) ≤ 2*t - 2 + 27/25*u^2 := by
  have hp (r : ℝ) : 0 < r^2 + u^2 := by positivity
  have hbig (r : ℝ) (hr : 1 ≤ r) :
      Real.log (r^2 + u^2) ≤ 2*r - 2 + 27/25*u^2 := by
    have hr0 : 0 < r := by linarith
    have h := Real.log_le_sub_one_of_pos (show 0 < (r^2 + u^2) / r^2 by positivity)
    rw [Real.log_div (hp r).ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    have hdiv : (r^2 + u^2) / r^2 ≤ 1 + u^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ r^2 - 1 by nlinarith)]
    linarith [sq_nonneg u, Real.log_le_sub_one_of_pos hr0]
  rcases le_or_gt 1 t with h|h
  · exact hbig _ h
  let f (r : ℝ) := Real.log (r^2 + u^2) - 2*r
  have hder (r : ℝ) : HasDerivAt f (2*r/(r^2+u^2) - 2) r := by
    have H := ((((hasDerivAt_id' r).pow 2).add_const (u^2)).log (hp r).ne').sub
      ((hasDerivAt_id' r).const_mul 2)
    convert H using 1
    norm_num
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun r => (hder r).continuousAt)
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  have ht' : f t ≤ f r := hm (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht,h.le⟩)
  suffices f r ≤ -2 + 27/25*u^2 by
    unfold f at ht' this
    linarith
  rcases eq_or_lt_of_le hr.1 with he|hr0
  · subst r
    unfold f
    have hle : (0:ℝ)^2 + u^2 ≤ 1/10 := by nlinarith
    linarith [Real.log_le_log (hp 0) hle, smallScale_log_tenth, sq_nonneg u]
  rcases eq_or_lt_of_le hr.2 with he|hr1
  · unfold f
    linarith [hbig r he.ge]
  have hl : IsLocalMax f r := hm.isLocalMax (Icc_mem_nhds hr0 hr1)
  have hzero := hl.hasDerivAt_eq_zero (hder r)
  rw [sub_eq_zero, div_eq_iff (hp r).ne'] at hzero
  exact smallScale_stationary hu hu' hr0 hr1 (by linarith)

private theorem smallScale_entropy (hc : 0 < c) (hc' : c ≤ 1) :
    c - 1 - Real.log c ≤ (1-c)^2 / (2*c) := by
  have hlog := radial_log_remainder (x := c⁻¹-1) (by
    rw [add_sub_cancel]
    positivity)
  rw [add_sub_cancel, Real.log_inv] at hlog
  have hfrac : (1-c)^2 / (2*c) ≤ 3*(c⁻¹-1)^2/(6+4*(c⁻¹-1)) := by
    have hp : 0 < 6+4*(c⁻¹-1) := by linarith [inv_pos.mpr hc]
    rw [le_div_iff₀ hp]
    field_simp
    linarith [mul_nonneg (sq_nonneg (1-c)) (sub_nonneg.mpr hc')]
  have hid : c - 1 + (c⁻¹-1) = 2 * ((1-c)^2 / (2*c)) := by field_simp; ring
  linarith

private theorem smallScale_constants (ha : 0 < a) (ha' : a ≤ 9/25)
    (he : c = 1-5/3*a^2) :
    0 < c ∧ c*a ≤ 3/10 ∧ Real.log a ≤ -c-c*a + 3/5*a^2 ∧
      c-1-Real.log c + 27/50*(c*a)^2 ≤ 3/5*a^2 := by
  have hc : 78/100 ≤ c := by nlinarith
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by nlinarith
  have hcub := mul_nonneg (sq_nonneg (a-9/25)) (show 0 ≤ a + 2*(9/25) by linarith)
  have he' := congrArg (fun x => x*a) he
  dsimp at he'
  refine ⟨hc0, by linarith, ?_, ?_⟩
  · have hlog := radial_log_remainder (x := 9/25-1) (by norm_num)
    norm_num at hlog
    have ht := Real.log_le_sub_one_of_pos (show 0 < a / (9/25) by positivity)
    rw [Real.log_div ha.ne' (by norm_num)] at ht
    linarith [sq_nonneg (a-9/25)]
  · have hh : (1-c)^2 / (2*c) ≤ 9/5 * (a^2)^2 := by
      rw [div_le_iff₀ (by positivity)]
      have h : (1-c)^2 = 25/9 * (a^2)^2 := by rw [he]; ring
      linarith [sq_nonneg (a^2), mul_nonneg (sq_nonneg (a^2)) (sub_nonneg.mpr hc)]
    have hq : c^2 ≤ 1 - 89/30*a^2 := by
      linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc1)]
    have ha2 : a^2 ≤ 13/100 := by nlinarith
    linarith [smallScale_entropy hc0 hc1, mul_le_mul_of_nonneg_left hq (sq_nonneg a),
      mul_le_mul_of_nonneg_left ha2 (sq_nonneg a), sq_nonneg a]

/-- A single affine bound at each translation. This also permits a
direction in the closed unit ball for a root at the centre. -/
theorem smallScale_factor (ha : 0 < a) (ha' : a ≤ 9/25) (he : c = 1-5/3*a^2)
    (hR : 0 ≤ R) (hd : d ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (hs : D^2 = R^2 - 2*a*R*d + a^2) :
    D ≤ Real.exp (c*R - c - c*a*d + 3/5*a^2) := by
  obtain ⟨hc, hu, hlog, hpen⟩ := smallScale_constants ha ha' he
  rcases eq_or_lt_of_le hD with hzero|hp
  · rw [← hzero]
    exact (Real.exp_pos _).le
  apply (Real.log_le_iff_le_exp hp).mp
  rcases le_or_gt R (a*d) with h|h
  · have hle : D ≤ a := by nlinarith [mul_le_mul_of_nonneg_left h hR]
    have h1 := Real.log_le_log hp hle
    linarith [mul_nonneg hc.le hR, mul_le_of_le_one_right (mul_pos hc ha).le hd]
  have hsq : (c*D)^2 ≤ (c*(R-a*d))^2 + (c*a)^2 := by
    rw [mul_pow, hs]
    linarith [sq_nonneg (c*a*d)]
  have h1 := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul hc.ne' hp.ne'] at h1
  have h2 := smallScale_pos (mul_pos hc ha) hu (mul_nonneg hc.le (sub_nonneg.mpr h.le))
  linarith

variable {m : ℕ} {y w : Fin m → ℂ}

/-- Multiplying the same support over the other roots gives an estimate for
the derivative at the selected root. The relaxed centre condition suffices
and follows, in particular, from the median condition. -/
theorem smallScale_product (ha : 0 < a) (ha' : a ≤ 9/25)
    (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1) (hr : RelaxedCentre7 y 0) :
    (∏ i, ‖(a : ℂ) - y i‖) ≤ Real.exp (1 - 5/3*a^2 + 3/5*((m : ℝ)*a^2)) := by
  obtain ⟨v, hv, hv', hsum⟩ := relaxed_full_direction_balance7 y hr
  let c := 1 - 5/3*a^2
  have hc : 0 < c := (smallScale_constants ha ha' (c := c) rfl).1
  have hlow : -(1 : ℝ) ≤ ∑ i, (v i).re := by
    rw [← Complex.re_sum]
    have hr := Complex.re_le_norm (-(∑ i, v i))
    rw [Complex.neg_re, norm_neg] at hr
    linarith
  have hs : (∑ i, ‖y i‖) = (m : ℝ) + 1 - a := by
    simp only [totalBudget, otherBudget, sub_zero, Complex.norm_of_nonneg ha.le] at hb
    linarith
  have hpiece (i : Fin m) : ‖(a : ℂ) - y i‖ ≤
      Real.exp (c*‖y i‖ - c - c*a*(v i).re + 3/5*a^2) := by
    have hy : ‖y i‖ * (v i).re = (y i).re := by
      by_cases hi : y i = 0
      · simp [hi]
      rw [hv i hi, unitDirection7, Complex.div_ofReal_re,
        mul_div_cancel₀ _ (norm_pos_iff.mpr hi).ne']
    apply smallScale_factor ha ha' rfl (norm_nonneg _) ((Complex.re_le_norm _).trans (hv' i))
      (norm_nonneg _)
    rw [norm_sub_rev, mul_assoc (2*a), hy]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hpiece i)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  change _ ≤ c + 3/5*((m : ℝ)*a^2)
  linarith only [mul_le_mul_of_nonneg_left hlow (mul_pos hc ha).le]

/-- Lower bound for λ = m a². This argument is valid even with closed
exclusion of the unit disk. -/
theorem smallScale_lower (hm : 31 ≤ m) (ha : 0 < a) (ha' : a ≤ 9/25)
    (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1) (hr : RelaxedCentre7 y 0)
    (hf : CriticalFactorization (a : ℂ) y w) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) :
    4 < (m : ℝ)*a^2 := by
  have hp : 1 ≤ ∏ j, ‖(a : ℂ) - w j‖ := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => zero_le_one) (fun j _ => hd j)
  have hl : (m : ℝ) + 1 ≤ ∏ i, ‖(a : ℂ) - y i‖ := by
    rw [← critical_product_identity (a : ℂ) y w hf]
    exact le_mul_of_one_le_right (by positivity) hp
  have hlog := (Real.log_le_iff_le_exp (by positivity)).mpr
    (hl.trans (smallScale_product ha ha' hb hr))
  have hmin : (2 : ℝ)^5 ≤ (m : ℝ) + 1 := by
    have h : (31 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := Real.log_le_log (by positivity) hmin
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9, sq_nonneg a]

/-- An all-degree near-centre region of size 2/√m for m ≥ 31. -/
theorem smallScale_strict (hm : 31 ≤ m) (ha : 0 < a) (ha' : a ≤ 9/25)
    (hb : totalBudget (a : ℂ) y 0 = (m : ℝ) + 1) (hr : RelaxedCentre7 y 0)
    (hl : (m : ℝ)*a^2 ≤ 4) :
    ∃ z : ℂ, Critical (a : ℂ) y z ∧ ‖z - (a : ℂ)‖ < 1 := by
  obtain ⟨w,hf⟩ := exists_critical_factorization (a : ℂ) y
  by_contra! h
  refine (not_lt_of_ge hl) (smallScale_lower hm ha ha' hb hr hf ?_)
  intro j
  rw [norm_sub_rev]
  exact h _ (critical_of_factorization _ _ _ hf j)

end
end Borcea
