import Borcea.TwoSites

/-!
# First variance for all collinear configurations

Rolle's theorem and the logarithmic derivative give two necessary inequalities if
no critical point lies strictly inside the proposed radius. Three elementary
estimates on the projected centre force strictness unless all other roots coincide.
-/

open Polynomial Finset
open scoped BigOperators
namespace Borcea
noncomputable section
namespace OnLine

variable {m : ℕ}

private lemma tangent {t b : ℝ} (ht : 1 < t) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    1 + 2 * b ≤ t + b * (1 / (t-1)) := by
  rw [← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < t - 1)]
  nlinarith [sq_nonneg (t-1-b)]

private lemma opposite {t : ℝ} (ht : t < -1) : -(1/2 : ℝ) < 1 / (t-1) := by
  rw [lt_div_iff_of_neg (by linarith : t - 1 < 0)]
  linarith

private lemma support_small {t c : ℝ} (ht : 1 < |t|) (hc : 0 ≤ c) (hd : c ≤ 1) :
    5/2 - c < |t-c| + 1/(t-1) + (1-c)*(1/(-t-1)) := by
  rcases lt_abs.mp ht with h | h
  · have h1 := tangent h (b := 1) (by norm_num) le_rfl
    have h2 := opposite (t := -t) (by linarith)
    rcases hd.eq_or_lt with e | h3
    · subst c
      linarith [le_abs_self (t-1)]
    · linarith [le_abs_self (t-c), mul_lt_mul_of_pos_left h2 (sub_pos.mpr h3)]
  · have h1 := tangent h (b := 1-c) (by linarith) (by linarith)
    linarith [neg_le_abs (t-c), opposite (t := t) (by linarith)]

private lemma support_middle {t c : ℝ} (ht : 1 < |t|) (hc : 1 ≤ c) (hd : c < 2) :
    2 - c/2 < |t-c| + 1/(t-1) := by
  rcases lt_abs.mp ht with h | h
  · have h1 := tangent h (b := 1) (by norm_num) le_rfl
    linarith [le_abs_self (t-c)]
  · linarith [neg_le_abs (t-c), opposite (t := t) (by linarith)]

private lemma support_far_strict {t c : ℝ} (ht : 1 < |t|) (hc : 2 ≤ c) (hne : t ≠ c) :
    1 < |t-c| + (c-1) * (1/(t-1)) := by
  rcases lt_abs.mp ht with h | h
  · rw [← mul_div_assoc, mul_one, ← sub_lt_iff_lt_add',
        lt_div_iff₀ (by linarith : 0 < t - 1)]
    rcases hne.lt_or_gt with h' | h'
    · nlinarith [mul_nonneg (abs_nonneg (t-c)) (by linarith : 0 ≤ t-1)]
    · rw [abs_of_pos (sub_pos.mpr h')]
      nlinarith
  · have h2 := opposite (t := t) (by linarith)
    linarith [neg_le_abs (t-c), mul_lt_mul_of_pos_left h2 (by linarith : 0 < c-1)]

private lemma support_far {t c : ℝ} (ht : 1 < |t|) (hc : 2 ≤ c) :
    1 ≤ |t-c| + (c-1) * (1/(t-1)) := by
  by_cases h : t = c
  · subst t
    rw [sub_self, abs_zero, zero_add, mul_div_cancel₀ _ (by linarith : c-1 ≠ 0)]
  · exact (support_far_strict ht hc h).le

private theorem cost_pos (hm : 2 ≤ m) (x : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i, 1 < |x i|)
    (hp : ∑ i, 1/(x i-1) ≤ 1) (hn : ∑ i, 1/(-x i-1) ≤ 1)
    (he : ¬ ∀ i j, x i = x j) :
    (m:ℝ) + 1 < |c| + ∑ i, |x i-c| := by
  rw [abs_of_nonneg hc]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have nonempty : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rcases le_total c 1 with h | h
  · have s := Finset.sum_lt_sum_of_nonempty nonempty (fun i _ => support_small (hx i) hc h)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at s
    nlinarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h)]
  rcases lt_or_ge c 2 with h2 | h2
  · have s := Finset.sum_lt_sum_of_nonempty nonempty (fun i _ => support_middle (hx i) h h2)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib] at s
    nlinarith
  · have he' : ¬ ∀ i, x i = c := fun h => he (fun i j => (h i).trans (h j).symm)
    push_neg at he'
    obtain ⟨j,hj⟩ := he'
    have v := Finset.sum_lt_sum (s := univ) (fun i _ => support_far (hx i) h2)
       ⟨j, mem_univ _, support_far_strict (hx j) h2 hj⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum] at v
    linarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ c-1)]

theorem cost (hm : 2 ≤ m) (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 1 < |x i|)
    (hp : ∑ i, 1/(x i-1) ≤ 1) (hn : ∑ i, 1/(-x i-1) ≤ 1)
    (he : ¬ ∀ i j, x i = x j) :
    (m:ℝ) + 1 < |c| + ∑ i, |x i-c| := by
  rcases le_total 0 c with h | h
  · exact cost_pos hm x c h hx hp hn he
  · have s := cost_pos hm (fun i => -x i) (-c) (by linarith)
      (by simpa using hx) hn (by simpa using hp)
      (by simpa using he)
    simpa only [neg_sub_neg, abs_neg, abs_sub_comm c] using s

def poly (x : Fin m → ℝ) : ℝ[X] := X * ∏ i, (X - C (x i))

private theorem derivative_linear {R : Type*} [CommRing R] (x : Fin m → R) :
    derivative (∏ i, (X - C (x i))) =
      ∑ i, ∏ j ∈ univ.erase i, (X - C (x j)) := by
  have h := Polynomial.derivative_prod (s := (univ : Finset (Fin m)).val)
    (f := fun i => X - C (x i))
  simp only [Polynomial.derivative_X_sub_C, mul_one] at h
  exact h

theorem eval_deriv (x : Fin m → ℝ) (t : ℝ) :
    (poly x).derivative.eval t =
     (∏ i, (t-x i)) + t * ∑ i, ∏ j ∈ univ.erase i, (t-x j) := by
  simp [poly, derivative_mul, derivative_linear, eval_prod, eval_finset_sum]

/-- A critical-point-free unit segment cannot contain a second zero. -/
theorem gap (x : Fin m → ℝ)
    (hs : ∀ t : ℝ, |t| < 1 → (poly x).derivative.eval t ≠ 0) :
    ∀ i, 1 < |x i| := by
  intro i
  by_contra! hi
  have h0 : (poly x).eval 0 = 0 := by simp [poly]
  have h1 : (poly x).eval (x i) = 0 := by
    simp only [poly, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  rcases lt_trichotomy (x i) 0 with h | h | h
  · obtain ⟨t, ht, hcrit⟩ := exists_hasDerivAt_eq_zero
      (f' := fun t => (poly x).derivative.eval t)
      h (poly x).continuous.continuousOn (h1.trans h0.symm)
      (fun t _ => (poly x).hasDerivAt t)
    exact hs t (abs_lt.mpr ⟨by linarith [(abs_le.mp hi).1, ht.1], by linarith [ht.2]⟩) hcrit
  · apply hs 0 (by norm_num)
    rw [eval_deriv, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])]
    ring
  · obtain ⟨t, ht, hcrit⟩ := exists_hasDerivAt_eq_zero
      (f' := fun t => (poly x).derivative.eval t)
      h (poly x).continuous.continuousOn (h0.trans h1.symm)
      (fun t _ => (poly x).hasDerivAt t)
    exact hs t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [(abs_le.mp hi).2, ht.2]⟩) hcrit

/-- The logarithmic derivative factor is nonnegative at both endpoints. -/
theorem endpoint (x : Fin m → ℝ)
    (hs : ∀ t : ℝ, |t| < 1 → (poly x).derivative.eval t ≠ 0)
    (s : ℝ) (hs' : |s| = 1) :
    (∑ i, s/(x i - s)) ≤ 1 := by
  have hx := gap x hs
  have he (t : ℝ) (ht : |t| ≤ 1) (i : Fin m) : x i - t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact (hx i).not_ge (e.symm ▸ ht)
  let f := fun t : ℝ => ∑ i, t / (x i - t)
  have hfc : ContinuousOn f (Set.Icc (-1) 1) := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    intro t ht
    exact he t (abs_le.mpr ht) i
  rcases lt_or_ge (f s) 1 with hlt | hf
  · exact hlt.le
  have q : Set.MapsTo (fun v : ℝ => s*v) (Set.Icc (0:ℝ) 1) (Set.Icc (-1:ℝ) 1) := by
    intro v hv
    apply abs_le.mp
    change |s*v| ≤ 1
    rw [abs_mul, hs', one_mul, abs_of_nonneg hv.1]; exact hv.2
  have cg := hfc.comp (continuousOn_const.mul continuousOn_id) q
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cg
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by simp [f], by simpa using hf⟩)
  let t := s*v
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := q hv
  have hft : f t = 1 := heq
  have hc : (poly x).derivative.eval t = 0 := by
    rw [eval_deriv, Finset.mul_sum]
    change (∑ i, t / (x i - t)) = 1 at hft
    have heq : (∑ i, t * ∏ j ∈ univ.erase i, (t-x j)) =
        - (∑ i, t / (x i - t)) * ∏ j, (t-x j) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_prod_erase univ (fun j => t - x j) (mem_univ i)]
      have hn := he t (abs_le.mpr ht) i
      have hp : t - x i = -(x i - t) := by ring
      rw [hp, ← mul_assoc, mul_neg, div_mul_cancel₀ _ hn]
      ring
    rw [heq, hft]
    ring

  have hv1 : v = 1 := by
    by_contra hn
    apply hs t _ hc
    unfold t
    rw [abs_mul, hs', one_mul, abs_of_nonneg hv.1]
    exact lt_of_le_of_ne hv.2 hn
  have hts : t = s := by simp [t, hv1]
  rw [hts] at hft
  exact hft.le

theorem impossible (hm : 2 ≤ m) (x : Fin m → ℝ) (c : ℝ)
    (hs : ∀ t : ℝ, |t| < 1 → (poly x).derivative.eval t ≠ 0)
    (he : ¬ ∀ i j, x i = x j) :
    (m:ℝ) + 1 < |c| + ∑ i, |x i-c| := by
  have e (u : ℝ) : (-1:ℝ) / (u - -1) = 1/(-u-1) := by
    rw [show -u-1 = -(u - -1) by ring, div_neg, neg_div]
  have hp := endpoint x hs 1 (by norm_num)
  have hn := endpoint x hs (-1) (by norm_num)
  simp only [e] at hn
  exact cost hm x c (gap x hs) hp hn he

/-- A real model critical point gives a complex critical point on the original line. -/
theorem transfer (hm : 1 ≤ m) (x : Fin m → ℝ) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = a + b*(x i : ℂ))
    (t : ℝ) (ht : (poly x).derivative.eval t = 0) :
    Critical a y (a+b*(t:ℂ)) := by
  unfold Critical targetPolynomial
  simp only [derivative_mul, derivative_X_sub_C, derivative_linear,
    eval_mul, eval_add, one_mul, eval_sub, eval_X, eval_C, eval_prod, eval_finset_sum]
  have h1 (j : Fin m) : a+b*(t:ℂ)-y j = b*((t-x j:ℝ):ℂ) := by
    rw [hy j, Complex.ofReal_sub]
    ring
  have h2 (j : Fin m) : (univ.erase j).card = m-1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, h2]
  rw [card_univ, Fintype.card_fin, ← Finset.mul_sum, add_sub_cancel_left]
  have htp := congrArg (fun z : ℝ => (z : ℂ)) ht
  simp only [eval_deriv, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_prod, Complex.ofReal_zero] at htp
  have hh : b ^ m = b * b ^ (m-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ, mul_comm]
  rw [hh]
  linear_combination b * b ^ (m-1) * htp

/-- Orthogonal projection onto the line only decreases the budget. -/
theorem budget (x : Fin m → ℝ) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = a + b*(x i : ℂ)) (hb : b ≠ 0) (c : ℂ) :
    ‖b‖ * (|((c-a)/b).re| + ∑ i, |x i - ((c-a)/b).re|) ≤ totalBudget a y c := by
  let z := (c-a)/b
  have he : b*z = c-a := mul_div_cancel₀ _ hb
  rw [mul_add, Finset.mul_sum, totalBudget, otherBudget]
  apply add_le_add
  · calc
      ‖b‖ * |z.re| ≤ ‖b‖ * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (norm_nonneg _)
      _ = ‖a-c‖ := by rw [← norm_mul, he, norm_sub_rev]
  · apply Finset.sum_le_sum
    intro i _
    have hh := Complex.abs_re_le_norm ((x i : ℂ)-z)
    rw [Complex.sub_re, Complex.ofReal_re] at hh
    apply (mul_le_mul_of_nonneg_left hh (norm_nonneg b)).trans
    rw [← norm_mul, mul_sub, he, hy i]
    apply le_of_eq
    congr 1
    ring

end OnLine

/-- Except when all the other roots coincide, every centre gives a strict bound. -/
theorem borceaAt_collinear_strict (hm : 1 ≤ m) (a : ℂ) (y : Fin m → ℂ) (c u : ℂ)
    (hu : ‖u‖ = 1) (hline : ∀ i, ∃ t : ℝ, y i = a + u * (t : ℂ))
    (hvar : ∃ i j, y i ≠ y j) :
    ∃ w : ℂ, Critical a y w ∧ ((m : ℝ)+1)*‖w-a‖ < totalBudget a y c := by
  obtain ⟨i,j,hij⟩ := hvar
  have hne : i ≠ j := fun e => hij (congrArg y e)
  have hm2 : 2 ≤ m := by omega
  have ht : 0 < totalBudget a y c := by
    have h : otherBudget y c > 0 := by
      by_cases hic : y i = c
      · have hn : y j ≠ c := fun e => hij (hic.trans e.symm)
        exact (norm_pos_iff.mpr (sub_ne_zero.mpr hn)).trans_le (other_root_le_budget y c j)
      · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hic)).trans_le (other_root_le_budget y c i)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) h
  let d := totalBudget a y c / ((m:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have heq : d * ((m:ℝ)+1) = totalBudget a y c := div_mul_cancel₀ _ (by positivity)
  let b := u * (d:ℂ)
  have hb : ‖b‖ = d := by
    rw [show b = u * (d:ℂ) from rfl, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  choose s hs using hline
  let x : Fin m → ℝ := fun j => s j / d
  have hy (j : Fin m) : y j = a + b * (x j : ℂ) := by
    rw [hs, show x j = s j / d from rfl, Complex.ofReal_div]
    unfold b
    rw [mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  by_contra hbad
  have hg (t : ℝ) (ht : |t| < 1) : (OnLine.poly x).derivative.eval t ≠ 0 := by
    intro h
    apply hbad
    refine ⟨a+b*(t:ℂ), OnLine.transfer hm x a b y hy t h, ?_⟩
    rw [add_sub_cancel_left, norm_mul, hb, Complex.norm_real, Real.norm_eq_abs, ← heq]
    rw [mul_comm d ((m:ℝ)+1)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact mul_lt_of_lt_one_right hd ht
  have h1 := OnLine.impossible hm2 x ((c-a)/b).re hg (by
    intro hc
    exact hij (by rw [hy i, hy j, hc i j]))
  have h2 := OnLine.budget x a b y hy (norm_pos_iff.mp (hb.symm ▸ hd)) c
  rw [hb, ← heq] at h2
  exact (mul_lt_mul_of_pos_left h1 hd).not_ge h2

/-- First variance at any selected zero and any complex centre for collinear roots. -/
theorem borceaAt_collinear (hm : 1 ≤ m) (a : ℂ) (y : Fin m → ℂ) (c u : ℂ)
    (hu : ‖u‖ = 1) (hline : ∀ i, ∃ t : ℝ, y i = a + u * (t : ℂ)) :
    BorceaAt a y c := by
  by_cases hvar : ∃ i j, y i ≠ y j
  · obtain ⟨w,hw,hd⟩ := borceaAt_collinear_strict hm a y c u hu hline hvar
    exact ⟨w,hw,hd.le⟩
  · push_neg at hvar
    exact borceaAt_coincident_others hm a (y ⟨0,hm⟩) y c (fun j => hvar j _)

/-- For a collinear configuration, the nearest critical distance equals the minimum
    mean cost iff all the other roots coincide. Both minima have explicit witnesses. -/
theorem collinear_sharp_iff (hm : 1 ≤ m) (a : ℂ) (y : Fin m → ℂ) (u : ℂ)
    (hu : ‖u‖ = 1) (hline : ∀ i, ∃ t : ℝ, y i = a + u * (t : ℂ)) :
    (∃ c : ℂ, IsGeometricMedian a y c ∧ ∃ w, Critical a y w ∧
      ((m : ℝ) + 1) * ‖w - a‖ = totalBudget a y c ∧
      ∀ z, Critical a y z → ‖w - a‖ ≤ ‖z - a‖) ↔
    (∃ b : ℂ, ∀ i, y i = b) := by
  constructor
  · rintro ⟨c,_,w,_,he,hmin⟩
    by_cases hvar : ∃ i j, y i ≠ y j
    · obtain ⟨z,hz,hd⟩ := borceaAt_collinear_strict hm a y c u hu hline hvar
      have hle := mul_le_mul_of_nonneg_left (hmin z hz) (show 0 ≤ (m:ℝ)+1 by positivity)
      rw [he] at hle
      exact (hd.not_ge hle).elim
    · push_neg at hvar
      exact ⟨y ⟨0,hm⟩, fun j => hvar j _⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,coincident_others_sharp hm a b y hb⟩

theorem borceaAt_real_roots (hm : 1 ≤ m) (a : ℝ) (y : Fin m → ℝ) (c : ℂ) :
    BorceaAt (a:ℂ) (fun i => (y i : ℂ)) c := by
  apply borceaAt_collinear hm _ _ _ 1 norm_one
  intro i
  exact ⟨y i-a, by simp⟩

end
end Borcea
