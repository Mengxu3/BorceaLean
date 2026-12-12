import Borcea.OuterDisk
import Borcea.Normalize

open Polynomial Finset

namespace Borcea.Small
noncomputable section

/-! The two disk tests and the product test of Section 3. The disk tests
follow simultaneously by applying the squared norm inequality to a tuple
of deleted products. This also handles multiple roots and the boundary. -/

variable {m : ℕ} {q : Fin m → ℂ} {B : ℝ} {U : ℂ}

private theorem energy (x : Fin m → ℂ) (hx : ∑ i, x i = 0) (a z : ℂ) :
    ∑ i, ‖a + z * x i‖ ^ 2 =
      (m : ℝ) * ‖a‖ ^ 2 + ‖z‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have expand (b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * dot7 b a + ‖b‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, dot7]
    ring
  simp_rw [expand, norm_mul, mul_pow]
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← dot_sum7,
    ← Finset.mul_sum, hx, ← Finset.mul_sum]
  simp [dot7]

private theorem centered (hU : ∑ i, q i = (m : ℂ) * U) :
    ∑ i, (q i - U) = 0 := by
  simp [sum_sub_distrib, hU]

private theorem variance (hq : ∀ i, ‖q i‖ ≤ B) (hU : ∑ i, q i = (m : ℂ) * U) :
    ∑ i, ‖q i - U‖ ^ 2 ≤ (m : ℝ) * (B ^ 2 - ‖U‖ ^ 2) := by
  have e := energy (fun i => q i - U) (centered hU) U 1
  simp only [one_mul, add_sub_cancel, norm_one, one_pow] at e
  have hb := sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hq i) 2)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  linarith only [hb, e]

/-- Product test in squared form, avoiding fractional powers. -/
theorem product_test (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ B)
    (hU : ∑ i, q i = (m : ℂ) * U) (z : ℂ) :
    ‖(∏ i, (X - C (q i))).eval z‖ ^ 2 ≤
      (B ^ 2 + ‖z‖ ^ 2 - 2 * (star z * U).re) ^ m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have e := energy (fun i => q i - U) (centered hU) (z - U) (-1)
  have shift (i : Fin m) : z - U + -1 * (q i - U) = z - q i := by ring
  simp only [shift, norm_neg, norm_one, one_pow, one_mul] at e
  have ex : ‖z - U‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star z * U).re + ‖U‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [ex] at e
  simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod, ← Finset.prod_pow]
  refine (amgm_fin_pow hm (fun i => ‖z - q i‖ ^ 2) (fun _ => sq_nonneg _)).trans ?_
  refine pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hm'.le) ?_ m
  apply (div_le_iff₀ hm').mpr
  linarith only [e, variance hq hU]

private theorem schur_identity (B : ℝ) (P S U : ℂ) :
    ‖((B ^ 2 : ℝ) : ℂ) * S - star U * P‖ ^ 2 =
      B ^ 2 * ‖P - U * S‖ ^ 2 +
        (B ^ 2 - ‖U‖ ^ 2) * (B ^ 2 * ‖S‖ ^ 2 - ‖P‖ ^ 2) := by
  simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem cauchy (x y : Fin m → ℂ) :
    ‖∑ i, x i * y i‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

private theorem transfer (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ B)
    (hU : ∑ i, q i = (m : ℂ) * U) (z P S : ℂ) (hz : B ≤ ‖z‖)
    (x : Fin m → ℂ) (hx : ∑ i, x i = 0)
    (h : ∀ i, P + z * x i = q i * (S + x i)) :
    ‖P‖ ≤ B * ‖S‖ ∧ ‖z‖ * ‖P - U * S‖ ≤ ‖((B ^ 2 : ℝ) : ℂ) * S - star U * P‖ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hB := (norm_nonneg _).trans (hq ⟨0, hm⟩)
  have hz' := sub_nonneg.mpr (pow_le_pow_left₀ hB hz 2)
  have hV := variance hq hU
  have hU' : 0 ≤ B ^ 2 - ‖U‖ ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hm'
    exact (sum_nonneg (fun _ _ => sq_nonneg _)).trans hV
  have e : (‖z‖ ^ 2 - B ^ 2) * (∑ i, ‖x i‖ ^ 2) ≤
      (m : ℝ) * (B ^ 2 * ‖S‖ ^ 2 - ‖P‖ ^ 2) := by
    have bound (i : Fin m) : ‖P + z * x i‖ ^ 2 ≤ B ^ 2 * ‖S + (1 : ℂ) * x i‖ ^ 2 := by
      rw [h, norm_mul, mul_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq i) 2) (sq_nonneg _)
    have e' := sum_le_sum (s := univ) (fun i _ => bound i)
    rw [← Finset.mul_sum, energy x hx P z, energy x hx S 1, norm_one, one_pow, one_mul] at e'
    linarith only [e']
  constructor
  · have h' : 0 ≤ B ^ 2 * ‖S‖ ^ 2 - ‖P‖ ^ 2 :=
      nonneg_of_mul_nonneg_right
        ((mul_nonneg hz' (sum_nonneg (fun _ _ => sq_nonneg _))).trans e) hm'
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [mul_pow]
    exact sub_nonneg.mp h'
  have he : ∑ i, (q i - U) * x i = (m : ℂ) * (P - U * S) := by
    have hi (i : Fin m) : (q i - U) * x i = P + z * x i - q i * S - U * x i := by
      rw [h]; ring
    simp_rw [hi]
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul, hU,
      ← Finset.mul_sum, ← Finset.mul_sum, hx, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hs := cauchy (fun i => q i - U) x
  rw [he, norm_mul, Complex.norm_natCast, mul_pow] at hs
  have hd : (‖z‖ ^ 2 - B ^ 2) * ‖P - U * S‖ ^ 2 ≤
      (B ^ 2 - ‖U‖ ^ 2) * (B ^ 2 * ‖S‖ ^ 2 - ‖P‖ ^ 2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
    calc
      _ = (‖z‖ ^ 2 - B ^ 2) * ((m : ℝ) ^ 2 * ‖P - U * S‖ ^ 2) := by ring
      _ ≤ (‖z‖ ^ 2 - B ^ 2) * (((m : ℝ) * (B ^ 2 - ‖U‖ ^ 2)) * ∑ i, ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hs.trans (mul_le_mul_of_nonneg_right hV (sum_nonneg (fun _ _ => sq_nonneg _)))) hz'
      _ = ((m : ℝ) * (B ^ 2 - ‖U‖ ^ 2)) * ((‖z‖ ^ 2 - B ^ 2) * ∑ i, ‖x i‖ ^ 2) := by ring
      _ ≤ ((m : ℝ) * (B ^ 2 - ‖U‖ ^ 2)) * ((m : ℝ) * (B ^ 2 * ‖S‖ ^ 2 - ‖P‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left e (mul_nonneg hm'.le hU')
      _ = _ := by ring
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, schur_identity]
  linarith only [hd]

/-- Both exterior disk tests. We also allow equality in the radius condition. -/
theorem disk_test (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ B)
    (hU : ∑ i, q i = (m : ℂ) * U) (z : ℂ) (hz : B ≤ ‖z‖) :
    let f := ∏ i, (X - C (q i))
    let S := f.derivative.eval z
    let P := z * S - (m : ℂ) * f.eval z
    ‖P‖ ≤ B * ‖S‖ ∧ ‖z‖ * ‖P - U * S‖ ≤ ‖((B ^ 2 : ℝ) : ℂ) * S - star U * P‖ := by
  intro f S P
  let v (i : Fin m) := ∏ j ∈ univ.erase i, (z - q j)
  have hS : S = ∑ i, v i := by
    simp [S, f, v, derivative_finset_linear8B, eval_finset_sum, eval_prod]
  have hv (i : Fin m) : (z - q i) * v i = f.eval z := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C]
    exact mul_prod_erase _ (fun i => z - q i) (mem_univ i)
  let x (i : Fin m) := (m : ℂ) * v i - S
  have hx : ∑ i, x i = 0 := by
    simp [x, sum_sub_distrib, ← Finset.mul_sum, hS]
  apply transfer hm hq hU z P S hz x hx
  intro i
  unfold x P
  rw [← hv i]
  ring


variable {a : ℂ} {y w : Fin m → ℂ}

private theorem scaled_product (s : Finset (Fin m)) (a z : ℂ) (hz : z ≠ 0) (y : Fin m → ℂ) :
    z ^ s.card * (∏ i ∈ s, (a + z⁻¹ - y i)) = ∏ i ∈ s, (1 + z * (a - y i)) := by
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  field_simp
  ring

private theorem reversed_derivative (hf : CriticalFactorization a y w) (z : ℂ) :
    ((m : ℂ) + 1) * ∏ j, (1 + z * (a - w j)) =
      (∏ i, (1 + z * (a - y i))) +
        ∑ i, ∏ j ∈ univ.erase i, (1 + z * (a - y j)) := by
  by_cases hz : z = 0
  · simp [hz, add_comm]
  have he := congrArg (Polynomial.eval (a + z⁻¹)) hf
  simp only [targetPolynomial, derivative_mul, derivative_X_sub_C,
    derivative_finset_linear8B, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_prod, eval_finset_sum, one_mul, add_sub_cancel_left] at he
  have ed (i : Fin m) : ∏ j ∈ univ.erase i, (1 + z * (a - y j)) =
      z ^ m * z⁻¹ * ∏ j ∈ univ.erase i, (a + z⁻¹ - y j) := by
    rw [← scaled_product _ a z hz y]
    congr 1
    rw [← div_eq_mul_inv, eq_div_iff hz]
    rw [← pow_succ, card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  simp_rw [ed]
  rw [← scaled_product _ a z hz w, ← scaled_product _ a z hz y,
    card_univ, Fintype.card_fin, ← Finset.mul_sum]
  linear_combination -z ^ m * he

private theorem reciprocal_product (s : Finset (Fin m)) (a z : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, a - y i ≠ 0) :
    (∏ i ∈ s, (a - y i)) * (∏ i ∈ s, (z - (y i - a)⁻¹)) =
      ∏ i ∈ s, (1 + z * (a - y i)) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [show y i - a = -(a - y i) by ring, inv_neg, sub_neg_eq_add, mul_add, mul_inv_cancel₀ (hy i)]
  ring

/-- The derivative identity after inverting at the distinguished zero.
The other zeros and the critical points may both have repetitions. -/
theorem reciprocal_polynomial (hf : CriticalFactorization a y w)
    (hw : ∀ j, a - w j ≠ 0) :
    let g := ∏ i, (X - C (y i - a)⁻¹)
    (∏ j, (X - C (w j - a)⁻¹)) = C ((m : ℂ) + 1) * g - X * g.derivative := by
  intro g
  have ha : (∏ i, (a - y i)) = ((m : ℂ) + 1) * ∏ j, (a - w j) := by
    have e := congrArg (Polynomial.eval a) hf
    rw [derivative_at_target] at e
    simpa [eval_prod] using e
  have hn : (∏ i, (a - y i)) ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (degree_complex_ne_zero m) (prod_ne_zero_iff.mpr fun i _ => hw i)
  have hy (i : Fin m) : a - y i ≠ 0 := prod_ne_zero_iff.mp hn i (mem_univ i)
  apply Polynomial.funext
  intro z
  let G := ∏ i, (z - (y i - a)⁻¹)
  let v (i : Fin m) := ∏ j ∈ univ.erase i, (z - (y j - a)⁻¹)
  let D := ∏ i, (a - y i)
  have ed (i : Fin m) : ∏ j ∈ univ.erase i, (1 + z * (a - y j)) =
      D * (G - z * v i) := by
    have hG : G = (z - (y i - a)⁻¹) * v i :=
      (mul_prod_erase univ (fun j => z - (y j - a)⁻¹) (mem_univ i)).symm
    have hD : D = (a - y i) * ∏ j ∈ univ.erase i, (a - y j) :=
      (mul_prod_erase univ (fun j => a - y j) (mem_univ i)).symm
    rw [← reciprocal_product _ a z y hy, hG, hD]
    change _ * v i = _
    rw [show y i - a = -(a - y i) by ring, inv_neg]
    field_simp [hy i]
    ring
  have he := reversed_derivative hf z
  simp_rw [ed] at he
  rw [← reciprocal_product _ a z w hw, ← reciprocal_product _ a z y hy,
    ← mul_assoc, ← ha, ← Finset.mul_sum, sum_sub_distrib,
    ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hs : g.derivative.eval z = ∑ i, v i := by
    simp [g, v, derivative_finset_linear8B, eval_prod, eval_finset_sum]
  have hg : g.eval z = G := by simp [g, G, eval_prod]
  rw [eval_sub, eval_mul, eval_mul, eval_X, eval_C, hs, hg]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  apply mul_left_cancel₀ hn
  change D * _ = D * G + D * ((m : ℂ) * G - z * ∑ i, v i) at he
  rw [he]
  unfold D
  ring

private theorem coeff_X_deriv (g : ℂ[X]) (n : ℕ) :
    (X * g.derivative).coeff n = g.coeff n * (n : ℂ) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- Twice the reciprocal first moment of the other zeros is the reciprocal
first moment of the critical points, with the same centre. -/
theorem reciprocal_sum (hm : 0 < m) (hf : CriticalFactorization a y w)
    (hw : ∀ j, a - w j ≠ 0) :
    ∑ j, (w j - a)⁻¹ = 2 * ∑ i, (y i - a)⁻¹ := by
  have hcoeff (r : Fin m → ℂ) :
      (∏ i, (X - C (r i - a)⁻¹)).coeff (m - 1) = -∑ i, (r i - a)⁻¹ := by
    simpa using Polynomial.prod_X_sub_C_coeff_card_pred univ (fun i => (r i - a)⁻¹)
      (by simpa using hm)
  have he := congrArg (fun p : ℂ[X] => p.coeff (m - 1)) (reciprocal_polynomial hf hw)
  dsimp only at he
  rw [hcoeff w, coeff_sub, coeff_C_mul, coeff_X_deriv, hcoeff y, Nat.cast_sub hm, Nat.cast_one] at he
  linear_combination -he

/-- Predicates checked by the small-degree search, written solely
in terms of the input zeros. -/
def Tests (a : ℂ) (y : Fin m → ℂ) (B : ℝ) (z : ℂ) : Prop :=
    let g := ∏ i, (X - C (y i - a)⁻¹)
    let f := C ((m : ℂ) + 1) * g - X * g.derivative
    let M := (2 * ∑ i, (y i - a)⁻¹) / (m : ℂ)
    let S := f.derivative.eval z
    let P := z * S - (m : ℂ) * f.eval z
    ‖f.eval z‖ ^ 2 ≤ (B ^ 2 + ‖z‖ ^ 2 - 2 * (star z * M).re) ^ m ∧
      (B ≤ ‖z‖ → ‖P‖ ≤ B * ‖S‖ ∧
        ‖z‖ * ‖P - M * S‖ ≤ ‖((B ^ 2 : ℝ) : ℂ) * S - star M * P‖)

/-- A lower bound for distances to critical points implies all three tests. -/
theorem necessary_tests (hm : 0 < m)
    (hB : ∀ t, Critical a y t → t ≠ a ∧ ‖(t - a)⁻¹‖ ≤ B) (z : ℂ) :
    Tests a y B z := by
  unfold Tests
  intro g f M S P
  obtain ⟨w, hw⟩ := exists_critical_factorization a y
  have hc (j : Fin m) := hB (w j) (critical_of_factorization a y w hw j)
  have hw' (j : Fin m) : a - w j ≠ 0 := sub_ne_zero.mpr (hc j).1.symm
  have hq (j : Fin m) : ‖(w j - a)⁻¹‖ ≤ B := (hc j).2
  have hM : ∑ j, (w j - a)⁻¹ = (m : ℂ) * M := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [reciprocal_sum hm hw hw']
    unfold M
    field_simp
  have hf : (∏ j, (X - C (w j - a)⁻¹)) = f := reciprocal_polynomial hw hw'
  unfold P S
  rw [← hf]
  exact ⟨product_test hm hq hM z, disk_test hm hq hM z⟩

/-- A failed first-variance bound imposes all the tests, for every
evaluation point and every sufficiently large reciprocal radius. -/
theorem failure_tests (hm : 0 < m) {c : ℂ} (hbad : ¬ BorceaAt a y c)
    (hcost : (m : ℝ) + 1 ≤ B * totalBudget a y c) (z : ℂ) : Tests a y B z := by
  have hn : 0 < (m : ℝ) + 1 := by positivity
  have hb : 0 ≤ totalBudget a y c :=
    add_nonneg (norm_nonneg _) (otherBudget_nonneg_step6 _ _)
  have hB : 0 < B := pos_of_mul_pos_left (hn.trans_le hcost) hb
  apply necessary_tests hm _ z
  intro t ht
  have h : totalBudget a y c < ((m : ℝ) + 1) * ‖t - a‖ :=
    lt_of_not_ge (fun h => hbad ⟨t, ht, h⟩)
  have hp : 0 < ‖t - a‖ := pos_of_mul_pos_right (hb.trans_lt h) hn.le
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hp), ?_⟩
  rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
  apply le_of_mul_le_mul_left _ hn
  have h' := hcost.trans (mul_le_mul_of_nonneg_left h.le hB.le)
  linarith only [h']

private theorem cost_as_sum (a c : ℂ) (y : Fin m → ℂ) :
    totalBudget a y c = ∑ i, ‖allRoots8 a y i - c‖ := by
  rw [Fin.sum_univ_succ, allRoots8_zero]
  simp only [allRoots8_succ, totalBudget, otherBudget]

/-- Lower bound on the first-variance cost from any balanced tuple of
vectors of norm at most one. -/
theorem dual_cost (a c : ℂ) (y : Fin m → ℂ) (v : Fin (m + 1) → ℂ)
    (hv : ∑ i, v i = 0) (hv' : ∀ i, ‖v i‖ ≤ 1) :
    (∑ i, star (v i) * allRoots8 a y i).re ≤ totalBudget a y c := by
  have e : ∑ i, star (v i) * allRoots8 a y i =
      ∑ i, star (v i) * (allRoots8 a y i - c) := by
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, ← star_sum, hv, star_zero,
      zero_mul, sub_zero]
  rw [e, Complex.re_sum, cost_as_sum]
  refine sum_le_sum (fun i _ => (Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (hv' _)

/-- Lower bound from any set of disjoint pairs of labelled roots. -/
theorem pair_cost {k : ℕ} (a c : ℂ) (y : Fin m → ℂ)
    (l r : Fin k ↪ Fin (m + 1))
    (hd : ∀ i j, l i ≠ r j) :
    ∑ i, ‖allRoots8 a y (l i) - allRoots8 a y (r i)‖ ≤ totalBudget a y c := by
  let F (i : Fin (m + 1)) := ‖allRoots8 a y i - c‖
  have hdis : Disjoint (univ.map l) (univ.map r) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨s, _, rfl⟩ := mem_map.mp hj
    obtain ⟨t, _, ht⟩ := mem_map.mp hj'
    exact hd s t ht.symm
  rw [cost_as_sum]
  calc
    _ ≤ ∑ i, (F (l i) + F (r i)) :=
      sum_le_sum (fun i _ => norm_sub_centre_le7 _ _ _)
    _ = ∑ j ∈ univ.map l ∪ univ.map r, F j := by
      rw [sum_union hdis, sum_map, sum_map, sum_add_distrib]
    _ ≤ ∑ j, F j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)


/-- If the total cost is the degree, a failure requires a second zero at
distance at most two. The argument uses the one-zero disk lemma with the
actual distances to the other roots. -/
theorem normalized_nearby_zero (hm : 0 < m)
    (hb : totalBudget a y 0 = (m : ℝ) + 1) (hbad : ¬ BorceaAt a y 0) :
    ∃ i, ‖a - y i‖ ≤ 2 := by
  by_contra! hsep
  have hsum : ‖a‖ + ∑ i, ‖y i‖ = (m : ℝ) + 1 := by
    simpa [totalBudget, otherBudget] using hb
  have ha : 1 < ‖a‖ := by
    by_contra! h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
    have hs := sum_lt_sum_of_nonempty hn
      (fun i _ => show 2 - ‖a‖ < ‖y i‖ by linarith only [norm_sub_le a (y i), hsep i])
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith only [hs, hsum, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  have hy : ∃ i, y i ≠ 0 := by
    by_contra! he
    exact hbad (gershgorinAt_implies_borceaAt (gc_zero_budget hm a y 0
      (by simp [otherBudget, he])))
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : 1 < ‖a - w - y i‖ := by
    rw [sub_right_comm]
    linarith only [hw, hsep i, norm_sub_norm_le (a - y i) w]
  have hne (w : ℂ) (hw : ‖w‖ ≤ 1) (i : Fin m) : a - w - y i ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (hl w hw i))
  let S (w : ℂ) := ∑ i, y i / (a - w - y i)
  let F (w : ℂ) := a - w * S w
  have hd (w : ℂ) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ F w := by
    have ds : DifferentiableAt ℂ S w := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact (differentiableAt_const _).div
        (((differentiableAt_const _).sub differentiableAt_fun_id).sub_const (y i)) (hne w hw i)
    exact (differentiableAt_const _).sub (differentiableAt_fun_id.mul ds)
  have hb' (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ < (m : ℝ) + 1 := by
    apply lt_of_le_of_lt (norm_sub_le a (w * S w))
    rw [norm_mul, hw, one_mul, ← hsum]
    apply add_lt_add_left
    refine lt_of_le_of_lt (norm_sum_le _ _) (sum_lt_sum ?_ ?_)
    · intro i _
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (hl w hw.le i).le
    · obtain ⟨i, hi⟩ := hy
      refine ⟨i, mem_univ i, ?_⟩
      rw [norm_div]
      exact div_lt_self (norm_pos_iff.mpr hi) (hl w hw.le i)
  obtain ⟨w, hw, he⟩ := disk_zero_of_boundary hd hb'
  have hn : a - w ≠ 0 := sub_ne_zero.mpr (by intro h'; rw [h'] at ha; exact ha.not_ge hw)
  apply hbad
  refine ⟨a - w, critical_from_disk_zero a w y (hne w hw) hn he, ?_⟩
  rw [hb]
  simpa using mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (m : ℝ) + 1)

/-- Every failing configuration has a second labelled zero within twice
the mean distance to the specified centre. -/
theorem nearby_zero (hm : 0 < m) {c : ℂ} (hbad : ¬ BorceaAt a y c) :
    ∃ i, ((m : ℝ) + 1) * ‖a - y i‖ ≤ 2 * totalBudget a y c := by
  have hpos : 0 < totalBudget a y c := by
    have ha : a ≠ c := by
      intro he
      subst c
      exact hbad (borcea_at_target_centre hm a y)
    exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr ha))
      (otherBudget_nonneg_step6 _ _)
  let R := ((m : ℝ) + 1) / totalBudget a y c
  have hR : 0 < R := div_pos (by positivity) hpos
  let s : ℂ := R
  let t := -(s * c)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hs' : ‖s‖ = R := Complex.norm_of_nonneg hR.le
  have hc : affinePoint s t c = 0 := by simp [t, affinePoint]
  have hbudget := totalBudget_affine a y c s t
  rw [hc, hs', show R * totalBudget a y c = (m : ℝ) + 1 from div_mul_cancel₀ _ hpos.ne'] at hbudget
  have hbad' := mt (borcea_affine_iff a y c s t hs).mp hbad
  rw [hc] at hbad'
  obtain ⟨i, hi⟩ := normalized_nearby_zero hm hbudget hbad'
  rw [affine_difference, norm_mul, hs'] at hi
  unfold R at hi
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hi
  exact ⟨i, hi⟩

/-- With nearest other zero at unit distance these are the universal
lower cost and upper individual distance estimates. -/
theorem nearest_unit_bounds (hm : 0 < m) {c : ℂ} (hbad : ¬ BorceaAt a y c)
    (hu : ∀ i, 1 ≤ ‖a - y i‖) :
    ((m : ℝ) + 1) / 2 ≤ totalBudget a y c ∧
      (∀ i, ‖a - y i‖ ≤ totalBudget a y c) ∧ ∀ z, Tests a y 2 z := by
  obtain ⟨i, hi⟩ := nearby_zero hm hbad
  have hcost : (m : ℝ) + 1 ≤ 2 * totalBudget a y c := by
    have he := mul_le_mul_of_nonneg_left (hu i) (by positivity : 0 ≤ (m : ℝ) + 1)
    linarith only [he, hi]
  refine ⟨by linarith only [hcost], ?_, failure_tests hm hbad hcost⟩
  intro j
  refine (norm_sub_centre_le7 _ _ c).trans (add_le_add le_rfl ?_)
  exact single_le_sum (fun k _ => norm_nonneg (y k - c)) (mem_univ j)
end
end Borcea.Small
