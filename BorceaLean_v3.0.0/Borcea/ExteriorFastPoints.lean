import Borcea.ExteriorBTransfer

/-! Exact rational values of the remaining integer fractions. -/
namespace Borcea.Exterior.Fast

variable {i j n t T b : ℕ}

theorem branch (hn : 0 < n) :
    1 - ((j:ℚ)/n)*(T/S) ≤ 0 ↔ n*S ≤ j*T := by
  have hs := S_pos
  rw [sub_nonpos,div_mul_div_comm,one_le_div (by positivity)]
  norm_cast

theorem uF_has (hn : 0 < n) (hj : j*T < n*S) :
    (uF i j n T).Has (((i:ℚ)/n)*(1-((j:ℚ)/n)*(T/S))/(1+(j:ℚ)/n)^2) := by
  have hs := S_pos
  refine ⟨by dsimp [uF]; positivity,?_⟩
  have hh : T*j ≤ S*n := by rw [mul_comm T,mul_comm S]; exact hj.le
  dsimp only [uF]
  push_cast [Nat.cast_sub hh]
  rw [show 1+(j:ℚ)/n = ((n:ℚ)+j)/n by field_simp]
  field_simp

theorem wF_has (hn : 0 < n) :
    (wF j n T).Has (((T:ℚ)/S)*((j:ℚ)/n/(1+(j:ℚ)/n))) := by
  have hs := S_pos
  refine ⟨by dsimp [wF]; positivity,?_⟩
  dsimp only [wF]
  push_cast
  rw [show 1+(j:ℚ)/n = ((n:ℚ)+j)/n by field_simp]
  field_simp

theorem midF_has (hn : 0 < n) (hj : j*T < n*S) :
    (midF i j n T b).Has (((b:ℚ)/S)*((i:ℚ)/n)*(1-((j:ℚ)/n)*(T/S))/(1+(j:ℚ)/n)) := by
  have hs := S_pos
  refine ⟨by dsimp [midF]; positivity,?_⟩
  have hh : T*j ≤ S*n := by rw [mul_comm T,mul_comm S]; exact hj.le
  dsimp only [midF]
  push_cast [Nat.cast_sub hh]
  rw [show 1+(j:ℚ)/n = ((n:ℚ)+j)/n by field_simp]
  field_simp

theorem frac_has (hn : 0 < n) (hj : j*T < n*S) :
    F.Has ⟨j*S,S*n-T*j⟩ (((j:ℚ)/n)/(1-((j:ℚ)/n)*(T/S))) := by
  have hs := S_pos
  have hh : T*j < S*n := by rw [mul_comm T,mul_comm S]; exact hj
  refine ⟨Nat.sub_pos_of_lt hh,?_⟩
  dsimp only
  push_cast [Nat.cast_sub hh.le]
  rw [show 1-((j:ℚ)/n)*(T/S) = ((S:ℚ)*n-T*j)/(S*n) by field_simp,
    div_div_eq_mul_div]
  congr 1
  field_simp

theorem round_max (l : ℕ) (a b : ℚ) :
    ⌊(l:ℚ)*max a b⌋₊ = max ⌊(l:ℚ)*a⌋₊ ⌊(l:ℚ)*b⌋₊ := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ l)))]
  · rw [max_eq_left h, max_eq_left (Nat.floor_mono
      (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ l)))]

theorem round_min (l : ℕ) (g a b c d : ℚ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ⌊(l:ℚ)*(g + min (min a b*c) (min a b*d))⌋₊ =
      min ⌊(l:ℚ)*(g+min (a*c) (a*d))⌋₊ ⌊(l:ℚ)*(g+min (b*c) (b*d))⌋₊ := by
  have hmono (x y : ℚ) (h : x ≤ y) : ⌊(l:ℚ)*(g+min (x*c) (x*d))⌋₊ ≤
      ⌊(l:ℚ)*(g+min (y*c) (y*d))⌋₊ := by
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_min
      (mul_le_mul_of_nonneg_right h hc) (mul_le_mul_of_nonneg_right h hd)) _) (by positivity))
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (hmono _ _ h)]
  · rw [min_eq_right h,min_eq_right (hmono _ _ h)]

end Borcea.Exterior.Fast
