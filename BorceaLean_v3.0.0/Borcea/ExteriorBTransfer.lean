import Borcea.ExteriorFastOps

/-!
# Exact fractions for the exterior logarithm

The eight odd powers have common denominator 45045. Only the upper
endpoint needs the geometric tail, with the extra factor 17(y²−x²).
-/
namespace Borcea.Exterior.Fast


private theorem odd8_eq {x y : ℕ} (hy : 0 < y) :
    bSum ((x:ℚ)/y) 8 = 2*(odd8 x y:ℚ)/(45045*(y:ℚ)^15) := by
  norm_num [bSum,odd8]
  field_simp
  ring

private theorem xy_lt {i n t : ℕ} (ht : t ≤ S) (hi : i*t < n*S) :
    i*(S+t) < 2*S*n + i*(S-t) := by
  rw [Nat.mul_add,Nat.mul_sub]
  have hl := Nat.mul_le_mul_left i ht
  have he : 2*S*n = 2*(n*S) := by ring
  omega

private theorem arg_eq {i n t : ℕ} (hn : 0 < n) (ht : t ≤ S) (hi : i*t < n*S) :
    bZ ((i:ℚ)/n) ((t:ℚ)/S) =
      ((i*(S+t):ℕ):ℚ) / ((2*S*n+i*(S-t):ℕ):ℚ) := by
  have hs := S_pos
  have hlt : (i:ℚ)*t < (n:ℚ)*S := by exact_mod_cast hi
  have h₁ : 0 < (n:ℚ)*S-(i:ℚ)*t := sub_pos.mpr hlt
  have h₂ : 0 < 2*(S:ℚ)*n + i*((S:ℚ)-t) := by
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ht)))
  have hx : bArg ((i:ℚ)/n) ((t:ℚ)/S) =
      (i:ℚ)*(S+t) / ((n:ℚ)*S-(i:ℚ)*t) := by
    unfold bArg
    have hh : 0 < 1-((t:ℚ)/S)*(i/n) := by
      field_simp
      linarith only [hlt]
    field_simp
  rw [bZ,hx]
  push_cast [Nat.cast_sub ht]
  rw [div_add' _ _ _ h₁.ne',div_div_div_cancel_right₀ h₁.ne']
  congr 1
  ring

private theorem upper_eq {x y t : ℕ} (hxy : x < y) :
    (bSum ((x:ℚ)/y) 8 + 2*(1/17)*((x:ℚ)/y)^17/(1-((x:ℚ)/y)^2))/(1+(t:ℚ)/S) =
      let h := 17*(y^2-x^2)
      ((2*S*(odd8 x y*h + 45045*x^17):ℕ):ℚ)/((45045*y^15*(S+t)*h:ℕ):ℚ) := by
  have hs := S_pos
  have hy : 0 < y := by omega
  have hh : x^2 < y^2 := Nat.pow_lt_pow_left hxy (by decide)
  have hd : 0 < (y:ℚ)^2-x^2 := sub_pos.mpr (by exact_mod_cast hh)
  have he : 1-((x:ℚ)/y)^2 = ((y:ℚ)^2-x^2)/y^2 := by field_simp
  rw [odd8_eq hy,he]
  dsimp only
  push_cast [Nat.cast_sub hh.le]
  field_simp

theorem bloF_has {i n t : ℕ} (hn : 0 < n) (ht : t ≤ S) (hi : i*t < n*S) :
    (bloF i n t).Has (blo ((i:ℚ)/n) ((t:ℚ)/S)) := by
  have hs := S_pos
  have hy : 0 < 2*S*n+i*(S-t) := by positivity
  unfold F.Has bloF
  dsimp only
  refine ⟨by positivity,?_⟩
  rw [blo,arg_eq hn ht hi,odd8_eq hy]
  generalize 2*S*n+i*(S-t) = y at *
  generalize i*(S+t) = x
  push_cast
  field_simp

theorem bhiF_has {i n t : ℕ} (hn : 0 < n) (ht : t ≤ S) (hi : i*t < n*S) :
    (bhiF i n t).Has (bhi ((i:ℚ)/n) ((t:ℚ)/S)) := by
  have hs := S_pos
  have hxy := xy_lt ht hi
  have hh : 0 < (2*S*n+i*(S-t))^2 - (i*(S+t))^2 :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hxy (by decide))
  refine ⟨?_,?_⟩
  · unfold bhiF; dsimp only; positivity
  · rw [bhi,arg_eq hn ht hi]
    exact upper_eq hxy

private theorem split_part {A B C D i j n t : ℕ} (hn : 0 < n) (ht : t ≤ S)
    (h : D*t*i^2 < B*S*n^2 + C*(S-t)*j*n) :
    F.Has ⟨A*i^2*S,B*S*n^2+C*(S-t)*j*n-D*t*i^2⟩
      (A*((i:ℚ)/n)^2/(B+C*(1-(t:ℚ)/S)*(j/n)-D*(t/S)*((i:ℚ)/n)^2)) := by
  have hs := S_pos
  refine ⟨Nat.sub_pos_of_lt h,?_⟩
  dsimp only
  push_cast [Nat.cast_sub h.le,Nat.cast_sub ht]
  have hd : (B:ℚ)+C*(1-(t:ℚ)/S)*(j/n)-D*(t/S)*((i:ℚ)/n)^2 =
      (B*S*n^2+C*((S:ℚ)-t)*j*n-D*t*i^2)/(S*n^2:ℚ) := by
    field_simp
  rw [hd,div_div_eq_mul_div]
  congr 1
  field_simp

theorem splitF_has {i j n t : ℕ} (hn : 0 < n) (ht : 2*t ≤ S)
    (hij : i ≤ j) (hj : j ≤ 2*n) (hi : j*t < n*S) :
    (splitF i j n t).Has (Gsplit ((i:ℚ)/n) ((j:ℚ)/n) ((t:ℚ)/S)) := by
  have hs := S_pos
  have ht' : t ≤ S := by omega
  have ha := Nat.mul_le_mul_right i ((Nat.mul_le_mul_right t hij).trans hi.le)
  have hb := Nat.mul_le_mul_right (S*n) (hij.trans hj)
  have hc := Nat.mul_le_mul_right n
    (Nat.mul_le_mul (by omega : S ≤ 2*(S-t)) hij)
  have hh : 0 < S*n^2 := by positivity
  have h₁ : 3*t*i^2 < 24*S*n^2+8*(S-t)*j*n := by linarith only [ha,hb,hh,Nat.zero_le ((S-t)*j*n)]
  have h₂ : 45*t*i^2 < 72*S*n^2+56*(S-t)*j*n := by linarith only [ha,hb,hc,hh]
  unfold splitF Gsplit
  apply F.Has.plus
  · simpa using split_part (A:=3) hn ht' h₁
  · simpa using split_part (A:=27) hn ht' h₂

theorem tailF_has {i n T : ℕ} (hn : 0 < n) :
    (tailF i n T).Has (Gtail ((i:ℚ)/n) ((T:ℚ)/S)) := by
  have hs := S_pos
  have hi : 1 ≤ (i:ℚ)/n ↔ n ≤ i := by rw [one_le_div (by positivity)];norm_cast
  have hT : (T:ℚ)/S ≤ 3/10 ↔ 10*T ≤ 3*S := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm (T:ℚ)]
    norm_cast
  unfold tailF Gtail
  simp only [hi,hT]
  split
  next h =>
    split
    · refine ⟨by dsimp; positivity,?_⟩
      dsimp only
      push_cast [Nat.cast_sub (show 26*n ≤ 55*i by omega)]
      field_simp
    · refine ⟨by dsimp; positivity,?_⟩
      dsimp only
      push_cast
      field_simp
  · norm_num [F.Has]

end Borcea.Exterior.Fast
