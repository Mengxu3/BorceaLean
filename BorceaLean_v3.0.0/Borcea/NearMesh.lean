import Borcea.NearRay

/-! The exact linear weights in the short-radius comparison. -/
open Real MeasureTheory Set
namespace Borcea.Near
noncomputable section

theorem integral_abs_segment {a b k : ℝ} (hab : a ≤ b) (hk : k ≤ a ∨ b ≤ k) :
    (∫ x in a..b, |x-k|) = (b-a)*|a+b-2*k|/2 := by
  rcases hk with h|h
  · have he : (∫ x in a..b, |x-k|) = ∫ x in a..b, x-k := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact fun x hx => abs_of_nonneg (sub_nonneg.mpr (h.trans hx.1))
    rw [he, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonneg (by linarith : 0 ≤ a+b-2*k)]
    ring
  · have he : (∫ x in a..b, |x-k|) = ∫ x in a..b, k-x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx.2.trans h))]
    rw [he, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,intervalIntegral.integral_const,
      smul_eq_mul,abs_of_nonpos (by linarith : a+b-2*k ≤ 0)]
    ring

/-- Each step uses the exact integral of the distance to the chosen shift. -/
theorem integral_steps {a : ℝ} (ha : 0 ≤ a) {b k : ℕ} {f : ℝ → ℝ} {C : ℕ → ℝ}
    (hc : ∀ i < b, 0 ≤ C i)
    (hf : ∀ i < b, ∀ x ∈ Icc (a*((i:ℝ)/200)) (a*(((i:ℝ)+1)/200)),
      f x ≤ |x-a*((k:ℝ)/200)| * C i) :
    (∫ x in (0:ℝ)..(a*((b:ℝ)/200)), f x) ≤
      ∑ i ∈ Finset.range b, a^2 * |2*(i:ℝ)+1-2*(k:ℝ)| * C i / (2*200^2) := by
  by_cases hi : IntervalIntegrable f volume 0 (a*((b:ℝ)/200))
  · let v (i : ℕ) := a*((i:ℝ)/200)
    have hm : Monotone v := by
      intro i j hij
      unfold v
      gcongr
    have hz : v 0 = 0 := by simp [v]
    have hint (i : ℕ) (hi' : i < b) : IntervalIntegrable f volume (v i) (v (i+1)) := by
      apply hi.mono_set
      rw [uIcc_of_le (hm (Nat.le_succ i)), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc (by rw [← hz];exact hm (Nat.zero_le i)) (hm hi')
    have hi' := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hz] at hi'
    rw [← hi']
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : v (i+1) = a*(((i:ℝ)+1)/200) := by simp [v]
    have hup : (∫ x in v i..v (i+1), f x) ≤ ∫ x in v i..v (i+1), |x-v k| * C i := by
      apply intervalIntegral.integral_mono_on (hm (Nat.le_succ i)) (hint i hi')
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [h1]
      exact hf i hi'
    rw [intervalIntegral.integral_mul_const,integral_abs_segment (hm (Nat.le_succ i))
      (show v k ≤ v i ∨ v (i+1) ≤ v k by
        rcases le_or_gt k i with h|h
        · exact Or.inl (hm h)
        · exact Or.inr (hm h))] at hup
    refine hup.trans (le_of_eq ?_)
    unfold v
    rw [Nat.cast_succ, show a*((i:ℝ)/200)+a*(((i:ℝ)+1)/200)-2*(a*((k:ℝ)/200)) =
      a/200*(2*(i:ℝ)+1-2*(k:ℝ)) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a/200)]
    ring
  · rw [intervalIntegral.integral_undef hi]
    exact Finset.sum_nonneg fun i hi => by have := hc i (Finset.mem_range.mp hi); positivity

end
end Borcea.Near
