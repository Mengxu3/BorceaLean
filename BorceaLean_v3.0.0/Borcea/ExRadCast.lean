import Borcea.ExRadCode
import Borcea.ExRadReal

/-! Interpret the scaled integer boundary test over the reals. -/
namespace Borcea.Exterior.Boundary
noncomputable section

def val (i : ℤ) : ℝ := (i:ℝ) / 65536

theorem val_le {i j : ℤ} : val i ≤ val j ↔ i ≤ j := by
  simp [val,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<65536)]

theorem val_N : val N = 1 := by norm_num [N,val]
theorem val_zero : val 0 = 0 := by norm_num [val]
theorem val_neg : val (-N) = -1 := by norm_num [N,val]

theorem num_eq (s : Bool) (y p j : ℤ) (hy : N ≤ y) :
    (num s y p j:ℝ) = lin s (val y) (val p) (val j) * den y := by
  have h : 0 < (y:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<N) hy)
  cases s <;> norm_num [lin,slope,val,num,den,N] <;> field_simp <;> ring

theorem score_eq (Y p J : ℤ) : (score Y p J:ℝ) = poly (val Y) (val p) (val J) * (N:ℝ)^3 := by
  norm_num [score,poly,val,N]
  ring

set_option maxRecDepth 4096 in
theorem int_exp (s : Bool) (y Y p P j J : ℤ) (hy : N ≤ y)
    (h : score Y p J * (64*den y)^128 ≤
       N^3*(64*den y + min (num s y p j) (num s y P j))^128) :
    poly (val Y) (val p) (val J) ≤
      (1+min (lin s (val y) (val p) (val j)) (lin s (val y) (val P) (val j))/64)^128 := by
  have hd : 0 < den y := by
    have hpos : 0 < y := lt_of_lt_of_le (by decide : 0<N) hy
    unfold den
    exact mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) hpos
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have hd' : 0 < (den y:ℝ) := by exact_mod_cast hd
  have hv : (score Y p J:ℝ) * (64*(den y:ℝ))^128 ≤
      (N:ℝ)^3*(64*(den y:ℝ)+min (num s y p j:ℝ) (num s y P j:ℝ))^128 := by
    exact_mod_cast h
  rw [score_eq,num_eq _ _ _ _ hy,num_eq _ _ _ _ hy,
    ← min_mul_of_nonneg _ _ hd'.le] at hv
  let M := min (lin s (val y) (val p) (val j)) (lin s (val y) (val P) (val j))
  have he : 64*(den y:ℝ)+M*den y = (1+M/64)*(64*den y) := by ring
  rw [he,mul_pow (1+M/64),←mul_assoc ((N:ℝ)^3)] at hv
  have he' := (mul_le_mul_iff_left₀ (pow_pos (mul_pos (by norm_num) hd') 128 : 0 < (64*(den y:ℝ))^128)).mp hv
  rw [mul_comm _ ((N:ℝ)^3)] at he'
  exact (mul_le_mul_iff_right₀ (pow_pos hn 3 : 0 < (N:ℝ)^3)).mp he'

theorem lin_floor (s : Bool) {y p j : ℝ} (hy : 1 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hj : -1 ≤ j) : -64 ≤ lin s y p j := by
  have h : 0 ≤ y+p*j := by nlinarith
  unfold lin
  linarith [mul_nonneg h (show 0 ≤ 1+p/2-slope s y by linarith [slope_le s hy]),
    mul_nonneg hp (sub_nonneg.mpr hp')]

end
end Borcea.Exterior.Boundary
