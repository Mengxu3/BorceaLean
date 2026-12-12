import Borcea.NearExp
import Borcea.NearRadial

/-! Comparison of the three radial estimates with the rounded values. -/
namespace Borcea.Near
open Real Set
noncomputable section

theorem div_lower (n d : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
  rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))]
  exact_mod_cast Nat.div_mul_le_self n d

private theorem lower₁ (l t x y : ℕ) (hy : y ≤ 200) :
    (drop1 l x y:ℝ)/1000000000 ≤ gauge ((l:ℝ)/10000) ((t:ℝ)/10000)
      ((x:ℝ)/200) ((y:ℝ)/200) := by
  by_cases h : 10000*y*y ≤ 400*l*x
  · refine le_trans ?_ (le_max_left _ _)
    unfold drop1
    refine (div_le_div_of_nonneg_right (div_lower _ _ (by decide)) (by norm_num)).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub h]
    push_cast
    exact le_of_eq (by ring)
  · have hy' : (y:ℝ) ≤ 200 := by exact_mod_cast hy
    have hh : 0 ≤ 1-(y:ℝ)/200 := by linarith
    simp only [drop1, Nat.sub_eq_zero_of_le (le_of_not_ge h),zero_mul,Nat.zero_div,
      Nat.cast_zero,zero_div,gauge]
    exact le_max_of_le_right (le_max_of_le_left (by positivity))

private theorem lower₂ (l x y : ℕ) (hy : y ≤ 200) :
    (drop2 l x y:ℝ)/1000000000 ≤
      ((l:ℝ)/10000)*((x:ℝ)/200)*(1-(y:ℝ)/200)/(1+9/25*((y:ℝ)/200)) := by
  unfold drop2
  refine (div_le_div_of_nonneg_right (div_lower _ _ (by positivity)) (by norm_num)).trans ?_
  push_cast [Nat.cast_sub hy]
  apply le_of_eq
  field_simp
  ring

private theorem lower₃ (l t x y : ℕ) (hy : y ≤ 200) :
    (drop3 l t x y:ℝ)/1000000000 ≤
      max 0 (1-2*((t:ℝ)/10000))*((x:ℝ)/200)^2/(2*(1+6/25*((y:ℝ)/200))) +
      ((l:ℝ)/10000)*((x:ℝ)/200)*(1-(y:ℝ)/200)/(1+9/25*((y:ℝ)/200))^2 := by
  have ht : ((10000-2*t:ℕ):ℝ) = 10000*max 0 (1-2*((t:ℝ)/10000)) := by
    by_cases h : 2*t ≤ 10000
    · have h' : 2*(t:ℝ) ≤ 10000 := by exact_mod_cast h
      rw [Nat.cast_sub h,max_eq_right (by linarith : 0 ≤ 1-2*((t:ℝ)/10000))]
      push_cast
      ring
    · have h' : 10000 ≤ 2*(t:ℝ) := by exact_mod_cast (le_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),
        max_eq_left (by linarith : 1-2*((t:ℝ)/10000) ≤ 0)]
      simp
  rw [drop3,Nat.cast_add,add_div]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (div_lower _ _ (by positivity)) (by norm_num)).trans ?_
    push_cast [ht]
    apply le_of_eq
    field_simp
    ring
  · refine (div_le_div_of_nonneg_right (div_lower _ _ (by positivity)) (by norm_num)).trans ?_
    push_cast [Nat.cast_sub hy]
    apply le_of_eq
    field_simp
    ring

theorem decay_bound {m : ℕ} (r : Residual m) (ha : r.a ≤ 9/25)
    {p l t x y : ℕ} (hp : (p:ℝ)/1000 ≤ (m:ℝ)*r.a^2)
    (hl : (l:ℝ)/10000 ≤ (primitiveMean r.a r.w).re/r.a)
    (ht : (primitiveMean r.a r.w).re/r.a ≤ (t:ℝ)/10000)
    {z : ℝ} (hz : z ∈ Icc ((x:ℝ)/200) ((y:ℝ)/200)) (hy : y ≤ 200) :
    ‖endpointF9 r.a r.w (r.a*z)‖ ≤ (decay p l t x y:ℝ)/1000000000 := by
  have hy' : (y:ℝ) ≤ 200 := by exact_mod_cast hy
  let d := max (drop1 l x y) (max (drop2 l x y) (drop3 l t x y))
  have hd : (d:ℝ)/1000000000 ≤ gauge ((l:ℝ)/10000) ((t:ℝ)/10000)
      ((x:ℝ)/200) ((y:ℝ)/200) := by
    have h1 := lower₁ l t x y hy
    unfold d
    rw [Nat.cast_max,Nat.cast_max,← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000),
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000)]
    exact max_le h1 ((max_le_max (lower₂ l x y hy) (lower₃ l t x y hy)).trans
      (le_max_right _ _))
  have hh := mul_le_mul hp hd (by positivity) (by positivity)
  have hh' := div_lower (p*d) 1000 (by decide)
  rw [Nat.cast_mul] at hh'
  refine (radial_bound r ha (by positivity) hl ht (by positivity) hz (by linarith)).trans ?_
  unfold decay
  refine le_trans (exp_le_exp.mpr ?_) (exp_hi_bound (Nat.zero_le _))
  rw [Nat.cast_zero]
  unfold d at *
  linarith only [hh,hh']

end
end Borcea.Near
