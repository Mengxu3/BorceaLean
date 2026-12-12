import Borcea.Primitive

/-!
# The three radial estimates for the derivative product

The exponential form includes zeros of the product. The centre is zero
and the selected root is a positive real number. The only information
about critical points used here is the exclusion and the bound on their
sum of distances from zero.
-/

namespace Borcea
noncomputable section

variable {m : ℕ} {a x : ℝ} {w : Fin m → ℂ}

/-- The normalized change in a single factor from zero to the far endpoint. -/
def radialX (a : ℝ) (q : ℂ) : ℝ := (‖1 - (a : ℂ) * q‖ - 1) / a

/-- Mean square of the normalized changes. -/
def radialMoment (a : ℝ) (w : Fin m → ℂ) : ℝ :=
  (∑ j, (radialX a (reciprocal8 a w j)) ^ 2) / (m : ℝ)

/-- Sharp rational remainder in the logarithm bound. Along the segment
from 0 to x the gap has derivative with nonnegative numerator t³x⁴. -/
theorem radial_log_remainder (hx : 0 < 1 + x) :
    Real.log (1 + x) ≤ x - 3 * x ^ 2 / (6 + 4 * x) := by
  let f (t : ℝ) := t * x - Real.log (1 + t * x) - 3 * (t * x)^2 / (6 + 4 * (t * x))
  let g (t : ℝ) := 4 * t^3 * x^4 / ((1 + t * x) * (6 + 4 * (t * x))^2)
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + t*x := by
    rcases eq_or_lt_of_le ht.1 with he|he
    · rw [← he]
      norm_num
    · linarith [mul_pos he hx, ht.2]
  have hg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have h1 := hp t ht
    have h3 : 0 < 6 + 4 * (t * x) := by linarith
    have ht' := (hasDerivAt_id' t).mul_const x
    have hd := (ht'.sub ((ht'.const_add 1).log h1.ne')).sub
      (((ht'.pow 2).const_mul 3).div ((ht'.const_mul 4).const_add 6) h3.ne')
    unfold f g
    convert hd using 1
    dsimp
    have h4 := pow_ne_zero 2 h3.ne'
    rw [div_eq_iff (mul_ne_zero h1.ne' h4)]
    rw [sub_mul, mul_comm (1 + t * x), ← mul_assoc _ ((6 + 4 * (t * x)) ^ 2),
      ← mul_assoc _ ((6 + 4 * (t * x)) ^ 2), div_mul_cancel₀ _ h4]
    field_simp [h1.ne']
    ring
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun t ht => hg t (Set.Ioo_subset_Icc_self ht))
  have hgt : 0 ≤ g t := by
    have h1 := hp t (Set.Ioo_subset_Icc_self ht)
    have h2 := ht.1
    unfold g
    positivity
  rw [he] at hgt
  simp [f] at hgt
  linarith

private theorem radial_square (x : ℝ) (q : ℂ) :
    ‖1 - (x : ℂ) * q‖ ^ 2 = 1 - 2 * x * q.re + x ^ 2 * ‖q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

theorem radialX_end (ha : 0 < a) (q : ℂ) :
    1 + a * radialX a q = ‖1 - (a : ℂ) * q‖ := by
  unfold radialX
  rw [mul_div_cancel₀ _ ha.ne']
  ring

theorem radialX_bounds (ha : 0 < a) (q : ℂ) :
    -q.re ≤ radialX a q ∧ radialX a q ≤ ‖q‖ := by
  have hl := Complex.re_le_norm (1 - (a : ℂ) * q)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← radialX_end ha] at hl
  have hu := norm_sub_le (1 : ℂ) ((a : ℂ) * q)
  rw [← radialX_end ha, norm_one, norm_mul, Complex.norm_of_nonneg ha.le] at hu
  constructor <;> apply (mul_le_mul_iff_right₀ ha).mp <;> linarith

/-- The squared deficit in the chord bound, with no division by a factor. -/
theorem radial_chord (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (q : ℂ) :
    ‖1 - (x : ℂ) * q‖ ≤ 1 + x * radialX a q ∧
    (1 + x * radialX a q)^2 - ‖1 - (x : ℂ) * q‖^2 =
      2 * (x * (1 - x / a)) * (radialX a q + q.re) := by
  have hs : (1 + a * radialX a q)^2 = 1 - 2 * a * q.re + a^2 * ‖q‖^2 := by
    rw [radialX_end ha, radial_square]
  have he : (1 + x * radialX a q)^2 - ‖1 - (x : ℂ) * q‖^2 =
      2 * (x * (1 - x / a)) * (radialX a q + q.re) := by
    rw [radial_square]
    field_simp
    apply mul_left_cancel₀ ha.ne'
    linear_combination x^2 * hs
  refine ⟨?_, he⟩
  have hpos : 0 ≤ 1 + x * radialX a q := by
    have he' : 0 ≤ 1 + a * radialX a q := (radialX_end ha q).symm ▸ norm_nonneg _
    apply nonneg_of_mul_nonneg_right _ ha
    linarith [mul_nonneg hx he']
  have hd := sub_nonneg.mpr ((div_le_one ha).mpr hxa)
  have hq : 0 ≤ radialX a q + q.re := by linarith [(radialX_bounds ha q).1]
  apply le_of_sq_le_sq _ hpos
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ 2 * (x * (1 - x / a)) * (radialX a q + q.re) by
    positivity))

/-- Dividing a squared deficit by twice the upper endpoint gives a
linear deficit. -/
private theorem linear_deficit {A B D H : ℝ} (hA : B ≤ A)
    (hD : A ≤ D) (hD' : 0 < D) (he : A^2 - B^2 = 2 * H) :
    B ≤ A - H / D := by
  rw [le_sub_comm, div_le_iff₀ hD']
  have h := mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ 2 * D - (A + B) by linarith)
  linarith

/-- The logarithmic version uses the tangent to log at the interpolated
squared modulus. -/
private theorem log_deficit {A B D H : ℝ} (hB : 0 < B) (hA : B ≤ A)
    (hD : A ≤ D) (he : A^2 - B^2 = 2 * H) :
    Real.log B ≤ Real.log A - H / D^2 := by
  have hp := hB.trans_le hA
  have hH : 0 ≤ H := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < B^2 / A^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at hlog
  have he' : B^2 / A^2 - 1 = -2 * (H / A^2) := by
    field_simp
    linarith
  rw [he'] at hlog
  have hle := div_le_div_of_nonneg_left hH (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hD 2)
  linarith

/-- Two pointwise estimates using the same chord. -/
theorem radial_factor (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖1 - (x : ℂ) * q‖ ≤ Real.exp
      ((x - x * (1 - x / a) / (1 + x)) * radialX a q -
        (x * (1 - x / a) / (1 + x)) * q.re) ∧
    ‖1 - (x : ℂ) * q‖ ≤ Real.exp
      ((x - x * (1 - x / a) / (1 + x)^2) * radialX a q -
        (x * (1 - x / a) / (1 + x)^2) * q.re -
        (x^2 / (2 * (1 + 2*x/3))) * (radialX a q)^2) := by
  obtain ⟨hle, he⟩ := radial_chord ha hx hxa q
  rw [mul_assoc 2] at he
  have hle' : x * radialX a q ≤ x := mul_le_of_le_one_right hx ((radialX_bounds ha q).2.trans hq)
  have hD : 1 + x * radialX a q ≤ 1 + x := by linarith
  constructor
  · have h := linear_deficit hle hD (by positivity) he
    refine h.trans ?_
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by ring)
  by_cases hzero : ‖1 - (x : ℂ) * q‖ = 0
  · rw [hzero]
    exact (Real.exp_pos _).le
  have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hlog := log_deficit hpos hle hD he
  have hrem := radial_log_remainder (hpos.trans_le hle)
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ 3 * (x * radialX a q)^2 by positivity)
    (show 0 < 6 + 4 * (x * radialX a q) by linarith)
    (show 6 + 4 * (x * radialX a q) ≤ 6 + 4 * x by linarith)
  have hid : 3 * (x * radialX a q)^2 / (6 + 4 * x) =
      x^2 / (2 * (1 + 2*x/3)) * (radialX a q)^2 := by
    field_simp
    ring
  rw [hid] at hfrac
  apply (Real.log_le_iff_le_exp hpos).mp
  linear_combination hrem + hlog + hfrac


theorem radialX_sum (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    (∑ j, radialX a (reciprocal8 a w j)) ≤ 0 := by
  unfold radialX
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (primitive_factor_sum hd hw)) ha.le

private theorem radial_collect (hm : 0 < m) (ha : 0 < a)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ))
    (t s : ℝ) (ht : t ≤ x)
    (hf : ∀ j, ‖1 - (x : ℂ) * reciprocal8 a w j‖ ≤ Real.exp
      ((x - t) * radialX a (reciprocal8 a w j) - t * (reciprocal8 a w j).re -
        s * (radialX a (reciprocal8 a w j))^2)) :
    ‖endpointF9 a w x‖ ≤ Real.exp
      (-(m : ℝ) * (t * (primitiveMean a w).re + s * radialMoment a w)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : (primitiveMean a w).re = (∑ j, (reciprocal8 a w j).re) / (m : ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  rw [endpointF9, norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hf j)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, he, radialMoment]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (radialX_sum ha hd hw)
  refine (sub_le_sub (sub_le_sub h le_rfl) le_rfl).trans_eq ?_
  field_simp
  ring

theorem radial_first (hm : 0 < m) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hx : 0 ≤ x) :
    ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ) * ((primitiveMean a w).re * x - x^2/2)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl : (primitiveMean a w).re ≤ 1 := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum, div_le_one hmR]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (Complex.re_le_norm _).trans (primitive_reciprocal_le hd j))
    simpa using hs
  have hpos : 0 ≤ 1 - 2 * x * (primitiveMean a w).re + x^2 := by
    nlinarith [sq_nonneg (1-x)]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  refine (primitive_norm_sq hm hd x).trans ?_
  have h := Real.add_one_le_exp (-2 * x * (primitiveMean a w).re + x^2)
  refine (pow_le_pow_left₀ hpos (le_trans (le_of_eq (by ring)) h) m).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem radial_second (hm : 0 < m) (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ‖endpointF9 a w x‖ ≤ Real.exp
      (-(m : ℝ) * ((primitiveMean a w).re * x * (1 - x/a) / (1+x))) := by
  have ht : x * (1-x/a) ≤ x := mul_le_of_le_one_right hx (sub_le_self _ (by positivity))
  have h := radial_collect (x := x) hm ha hd hw (x * (1-x/a) / (1+x)) 0
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) (by
      intro j
      rw [zero_mul, sub_zero]
      exact (radial_factor ha hx hxa _ (primitive_reciprocal_le hd j)).1)
  exact h.trans_eq (by congr 1; ring)

theorem radial_third (hm : 0 < m) (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ) *
      (radialMoment a w * x^2 / (2 * (1 + 2*x/3)) +
       (primitiveMean a w).re * x * (1 - x/a) / (1+x)^2)) := by
  have ht : x * (1-x/a) ≤ x := mul_le_of_le_one_right hx (sub_le_self _ (by positivity))
  have ht' : x ≤ x * (1+x)^2 := le_mul_of_one_le_right hx (by nlinarith)
  have h := radial_collect (x := x) hm ha hd hw (x * (1-x/a) / (1+x)^2)
    (x^2 / (2 * (1 + 2*x/3))) ((div_le_iff₀ (by positivity)).mpr (ht.trans ht'))
    (fun j => (radial_factor ha hx hxa _ (primitive_reciprocal_le hd j)).2)
  exact h.trans_eq (by congr 1; ring)

/-- The paper's three radial bounds on the full closed segment, in one
statement. No logarithm is taken at a zero of the derivative. -/
theorem radial_norm (hm : 0 < m) (ha : 0 < a) (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖)
    (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ) * max
      ((primitiveMean a w).re * x - x^2/2) (max
      ((primitiveMean a w).re * x * (1 - x/a) / (1+x))
      (radialMoment a w * x^2 / (2 * (1 + 2*x/3)) +
       (primitiveMean a w).re * x * (1 - x/a) / (1+x)^2))) := by
  have hmax : ∀ {s t : ℝ}, ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ)*s) →
      ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ)*t) →
      ‖endpointF9 a w x‖ ≤ Real.exp (-(m : ℝ) * max s t) := by
    intro s t hs ht
    rcases le_total s t with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact hmax (radial_first hm hd hx)
    (hmax (radial_second hm ha hd hw hx hxa) (radial_third hm ha hd hw hx hxa))

/-- For a point with distance from the origin at least a², the loss in
the squared reciprocal modulus is absorbed by the endpoint deficit. -/
private theorem radial_moment_piece (ha : 0 < a) (ha' : a^2 + a ≤ 1)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (j : Fin m) :
    a^2 ≤ a^2 * (radialX a (reciprocal8 a w j))^2 +
      2*a * (reciprocal8 a w j).re + 2 * (‖w j‖ - 1) := by
  have hj : a^2 ≤ ‖w j‖ := by
    have h := (hd j).trans (norm_sub_le _ _)
    rw [Complex.norm_of_nonneg ha.le] at h
    linarith
  have hq := primitive_reciprocal_le hd j
  have h1 : 0 ≤ 2*‖w j‖ - a^2*(1 + ‖reciprocal8 a w j‖) := by
    linarith [mul_le_of_le_one_right (sq_nonneg a) hq]
  have hpos := mul_nonneg h1 (sub_nonneg.mpr hq)
  have he : a^2 * (radialX a (reciprocal8 a w j))^2 =
      1 - 2*a*(reciprocal8 a w j).re + a^2 * ‖reciprocal8 a w j‖^2 -
        2 * (‖w j‖ * ‖reciprocal8 a w j‖) + 1 := by
    rw [← radial_square, ← primitive_far_factor hd, ← radialX_end ha]
    ring
  rw [he]
  linarith only [hpos]

/-- In particular, the mean square bound needed for the small-radius
comparison holds throughout the larger range a²+a ≤ 1. -/
theorem radial_moment_lower (hm : 0 < m) (ha : 0 < a) (ha' : a^2 + a ≤ 1)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ)) :
    max 0 (1 - 2 * ((primitiveMean a w).re / a)) ≤ radialMoment a w := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : (primitiveMean a w).re = (∑ j, (reciprocal8 a w j).re) / (m : ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  rw [he, radialMoment]
  apply max_le (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hmR.le)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => radial_moment_piece ha ha' hd j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hs
  field_simp
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [hw, hs]

end
end Borcea
