import Borcea.CentralNodes
import Borcea.NearMesh

/-! # Integration of the central mesh bounds -/

open Real Set MeasureTheory
namespace Borcea.Central
noncomputable section

def rate (m G : ℝ) := m * exp (-m*G)

theorem rate_left {M n G : ℝ} (hm : 0 ≤ M) (h : M ≤ n) (hg : 1 ≤ M*G) :
    rate n G ≤ rate M G := by
  have he : n ≤ M * exp ((n-M)*G) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hm)
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h)]
  unfold rate
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem rate_right {N n G : ℝ} (hn : 0 ≤ n) (h : n ≤ N) (hg : N*G ≤ 1) :
    rate n G ≤ rate N G := by
  have he : n ≤ N * exp ((n-N)*G) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (hn.trans h))
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h)]
  unfold rate
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem rate_middle (n : ℝ) {G : ℝ} (hg : 0 < G) : rate n G ≤ (368/1000)/G := by
  rw [rate, le_div_iff₀ hg, mul_right_comm]
  have h : n*G ≤ exp (n*G-1) := by linarith [add_one_le_exp (n*G-1)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add, show n*G-1+ -n*G = -1 by ring, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith only [exp_one_gt_d9]

theorem abs_trapezoid {a b : ℝ} (hab : a ≤ b) (h : ℝ) :
    (∫ x in a..b, |x-h|) ≤ (b-a)*(|a-h|+|b-h|)/2 := by
  by_cases hh : h ≤ a ∨ b ≤ h
  · rw [Near.integral_abs_segment hab hh, show a+b-2*h = (a-h)+(b-h) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sub_nonneg.mpr hab)) (by norm_num)
  push Not at hh
  have hc : Continuous (fun x => |x-h|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a h) (hc.intervalIntegrable h b),
    Near.integral_abs_segment hh.1.le (Or.inr le_rfl),
    Near.integral_abs_segment hh.2.le (Or.inl le_rfl),
    abs_of_nonpos (show a+h-2*h ≤ 0 by linarith [hh.1]),
    abs_of_nonneg (show h+b-2*h ≥ 0 by linarith [hh.2]),
    abs_of_nonpos (sub_nonpos.mpr hh.1.le),abs_of_nonneg (sub_nonneg.mpr hh.2.le)]
  linarith only [mul_nonneg (sub_nonneg.mpr hh.1.le) (sub_nonneg.mpr hh.2.le)]

variable {p : ℕ → ℝ} {k : ℕ} {f : ℝ → ℝ} {C : ℕ → ℝ}

theorem mesh_sum (hp : Monotone p) (hc : ∀ i < k, 0 ≤ C i)
    (hf : ∀ i < k, IntervalIntegrable f volume (p i) (p (i+1)) →
      (∫ x in p i..p (i+1), f x) ≤ C i) :
    (∫ x in p 0..p k, f x) ≤ ∑ i ∈ Finset.range k, C i := by
  by_cases h : IntervalIntegrable f volume (p 0) (p k)
  · have hint (i : ℕ) (hi : i < k) : IntervalIntegrable f volume (p i) (p (i+1)) := by
      apply h.mono_set
      rw [uIcc_of_le (hp (Nat.le_succ i)), uIcc_of_le (hp (Nat.zero_le k))]
      exact Icc_subset_Icc (hp (Nat.zero_le i)) (hp hi)
    rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
    exact Finset.sum_le_sum fun i hi =>
      hf i (Finset.mem_range.mp hi) (hint i (Finset.mem_range.mp hi))
  · rw [intervalIntegral.integral_undef h]
    exact Finset.sum_nonneg fun i hi => hc i (Finset.mem_range.mp hi)

def trapezoid (p : ℕ → ℝ) (k : ℕ) (h : ℝ) (C : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (p (i+1)-p i)*(|p i-h|+|p (i+1)-h|)/2*C i

theorem mesh_trapezoid (hp : Monotone p) (hc : ∀ i < k, 0 ≤ C i) {h : ℝ}
    (hf : ∀ i < k, ∀ x ∈ Icc (p i) (p (i+1)), f x ≤ |x-h| * C i) :
    (∫ x in p 0..p k, f x) ≤ trapezoid p k h C := by
  unfold trapezoid
  refine mesh_sum hp (fun i hi => ?_) ?_
  · have := sub_nonneg.mpr (hp (Nat.le_succ i))
    have := hc i hi
    positivity
  · intro i hi hfi
    have hab := hp (Nat.le_succ i)
    refine (intervalIntegral.integral_mono_on hab hfi
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hf i hi)).trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (abs_trapezoid hab _) (hc i hi)

def rectangles (p : ℕ → ℝ) (k : ℕ) (C : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, (p (i+1)-p i)*C i

theorem mesh_rectangles (hp : Monotone p) (hc : ∀ i < k, 0 ≤ C i)
    (hf : ∀ i < k, ∀ x ∈ Icc (p i) (p (i+1)), f x ≤ C i) :
    (∫ x in p 0..p k, f x) ≤ rectangles p k C := by
  unfold rectangles
  refine mesh_sum hp (fun i hi => mul_nonneg (sub_nonneg.mpr (hp (Nat.le_succ i))) (hc i hi)) ?_
  intro i hi hfi
  refine (intervalIntegral.integral_mono_on (hp (Nat.le_succ i)) hfi
    intervalIntegrable_const (hf i hi)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

theorem tail {m : ℕ} (r : Residual m) (hp : Monotone p) (hc : ∀ i < k, 0 ≤ C i)
    (G : ℕ → ℝ) (hg : ∀ i < k, rate m (G i) ≤ C i)
    (hf : ∀ i < k, ∀ x ∈ Icc (p i) (p (i+1)), Bound r x (G i)) :
    m * (∫ x in p 0..p k, ‖endpointF9 r.a r.w x‖) ≤ rectangles p k C := by
  rw [← intervalIntegral.integral_const_mul]
  exact mesh_rectangles hp hc fun i hi x hx =>
    (mul_le_mul_of_nonneg_left (hf i hi x hx) (Nat.cast_nonneg m)).trans (hg i hi)

end
end Borcea.Central
