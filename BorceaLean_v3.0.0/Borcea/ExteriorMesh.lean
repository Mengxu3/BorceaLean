import Borcea.ExteriorNumeric
import Borcea.NearExp
import Borcea.Parts

/-! The exponential and the integral comparison at a clipped endpoint. -/
open Real Set MeasureTheory
namespace Borcea.Exterior
noncomputable section

theorem decayUpper_bound {x : ℚ} (hx : 0 ≤ x) : exp (-(x:ℝ)) ≤ (decayUpper x:ℝ) := by
  let n := ⌊x*1000000000⌋₊
  have ht : (n:ℝ) ≤ (x:ℝ)*1000000000 := by
    have hh : (n:ℚ) ≤ x*1000000000 := Nat.floor_le (by positivity)
    exact_mod_cast hh
  have hb := Near.exp_hi_bound (p:=0) (n:=n) (by omega)
  unfold decayUpper
  push_cast
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  push_cast
  linarith

theorem decayUpper_nonneg (x : ℚ) : 0 ≤ decayUpper x := by
  unfold decayUpper
  positivity

theorem meshTotal_sum (g : ℕ → ℚ) (k : ℕ) :
    (meshTotal g k:ℝ) = ∑ i ∈ Finset.range k, (⌈g i*1000000000⌉₊:ℝ) := by
  induction k with
  | zero => simp [meshTotal]
  | succ k ih => rw [meshTotal,Nat.cast_add,ih,Finset.sum_range_succ]

theorem meshCost_nonneg (n k : ℕ) (g : ℕ → ℚ) : 0 ≤ meshCost n k g := by
  unfold meshCost
  positivity

/-- The upper rectangles are summed all the way to the end of the
mesh. A pointwise bound is only needed up to the actual endpoint v. -/
theorem mesh_bound {n k s : ℕ} {v A : ℝ} {f : ℝ → ℝ} {g : ℕ → ℚ}
    (hn : 0 < n) (hA : 0 ≤ A) (hv : (s:ℝ)/n ≤ v)
    (hf : ∀ i < k, ∀ x : ℝ, ((s+i:ℕ):ℝ)/n ≤ x → x ≤ ((s+(i+1):ℕ):ℝ)/n → x ≤ v →
      f x ≤ A * (g i:ℝ)) :
    (∫ x in (s:ℝ)/n..min (((s+k:ℕ):ℝ)/n) v, f x) ≤ A * (meshCost n k g:ℝ) := by
  let u (i : ℕ) : ℝ := min (((s+i:ℕ):ℝ)/n) v
  have hm : Monotone u := by
    intro i j hij
    unfold u
    gcongr
  have hz : u 0 = (s:ℝ)/n := by simp only [u,Nat.add_zero,min_eq_left hv]
  change (∫ x in (s:ℝ)/n..u k, f x) ≤ _
  rw [← hz]
  have hs : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hint : IntervalIntegrable f volume (u 0) (u k)
  · have hstep (i : ℕ) (hi : i < k) : IntervalIntegrable f volume (u i) (u (i+1)) := by
      apply hint.mono_set
      rw [uIcc_of_le (hm (Nat.le_succ i)),uIcc_of_le (hm (Nat.zero_le _))]
      exact Icc_subset_Icc (hm (Nat.zero_le _)) (hm hi)
    have hadd := intervalIntegral.sum_integral_adjacent_intervals hstep
    rw [← hadd,meshCost]
    push_cast
    rw [meshTotal_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    let C := (⌈g i*1000000000⌉₊:ℝ)/1000000000
    have hC : 0 ≤ C := by unfold C; positivity
    have hu : (g i:ℝ) ≤ C := by
      unfold C
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000)]
      have h : g i*1000000000 ≤ (⌈g i*1000000000⌉₊:ℚ) := Nat.le_ceil _
      exact_mod_cast h
    by_cases hcut : ((s+i:ℕ):ℝ)/n ≤ v
    · have h1 : u i = ((s+i:ℕ):ℝ)/n := min_eq_left hcut
      have h2 : u (i+1) ≤ ((s+(i+1):ℕ):ℝ)/n := min_le_left _ _
      have h3 : u (i+1) - u i ≤ 1/n := by
        rw [h1]
        refine (sub_le_sub_right h2 _).trans_eq ?_
        push_cast
        ring
      have hle : (∫ x in u i..u (i+1), f x) ≤ (∫ _ in u i..u (i+1), A*C) := by
        apply intervalIntegral.integral_mono_on (hm (Nat.le_succ _)) (hstep i hi') intervalIntegrable_const
        intro x hx
        exact (hf i hi' x (h1 ▸ hx.1) (hx.2.trans h2)
          (hx.2.trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_left hu hA)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hle
      refine hle.trans ((mul_le_mul_of_nonneg_right h3 (mul_nonneg hA hC)).trans_eq ?_)
      unfold C
      ring
    · have h1 : u i = v := min_eq_right (le_of_not_ge hcut)
      have h2 : u (i+1) = v := le_antisymm (min_le_right _ _)
        (h1 ▸ hm (Nat.le_succ i))
      rw [h1,h2,intervalIntegral.integral_same]
      positivity
  · rw [intervalIntegral.integral_undef hint]
    exact mul_nonneg hA (by exact_mod_cast meshCost_nonneg n k g)

end
end Borcea.Exterior
