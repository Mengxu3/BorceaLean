import Borcea.FarSplitTree

/-!
# From the integer comparisons to the Section 4 error bound

On [a/256,b/256] the quantity H is bounded below by N/5120.
The ratio (1-u)/(max(k,1)*H) is bounded above by Q/K.
Clear the common denominator K^k before evaluating the polynomial.
-/
namespace Borcea.Far
noncomputable section

namespace ErrorCheck
variable {k a b : ℕ} {u : ℝ}

private def poly (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (k+1), ((k.choose j:ℝ)*((j+2).factorial:ℝ))*x^j

private theorem poly_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly k x := by
  unfold poly
  exact Finset.sum_nonneg (fun i _ => by positivity)

private theorem poly_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) : poly k x ≤ poly k y := by
  unfold poly
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx he _) (by positivity))

private theorem acc_sum (k a b j : ℕ) :
    acc k a b j = ∑ i ∈ Finset.range j, k.choose i * (i+2).factorial * Q a^i * K k b^(k-i) := by
  induction j with
  | zero => simp [acc]
  | succ i ih => rw [Finset.sum_range_succ,acc,ih]

private theorem poly_acc (hK : 0 < (K k b:ℝ)) :
    poly k ((Q a:ℝ)/K k b) = (acc k a b (k+1):ℝ)/(K k b:ℝ)^k := by
  rw [eq_div_iff (by positivity),poly, Finset.sum_mul, acc_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  push_cast
  rw [div_pow,show (K k b:ℝ)^k = (K k b:ℝ)^j*(K k b:ℝ)^(k-j) by
    rw [← pow_add,Nat.add_sub_of_le hj']]
  field_simp

private theorem error_poly (hH : 0 < H k u) :
    errorSum k u = poly k ((1-u)/max (k:ℝ) 1 / H k u)/(2*(H k u)^3) := by
  rw [eq_div_iff (by positivity), errorSum, poly, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, div_pow _ (H k u)]
  field_simp

private theorem endpoint (k b : ℕ) (hk : k ≤ 8) (hb : b ≤ 256) :
    (N k b:ℝ) = 5120-(64*((k:ℝ)+2)+5*b) := by
  unfold N
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

private theorem cell_bound (hk : k ≤ 8) (ha : a ≤ b) (hb : b ≤ 256)
    (hl : (a:ℝ) ≤ 256*u) (hh : 256*u ≤ b)
    (hpos : 0 < (N k b:ℝ)) :
    errorSum k u ≤ ((acc k a b (k+1):ℝ)/(K k b:ℝ)^k) / (2*((N k b:ℝ)/5120)^3) := by
  have h₀ : (N k b:ℝ)/5120 ≤ H k u := by
    rw [endpoint _ _ hk hb,H]
    linarith
  have hH : 0 < H k u := lt_of_lt_of_le (by positivity) h₀
  have hK : (K k b:ℝ) = max (k:ℝ) 1 * N k b := by unfold K; push_cast; rfl
  have hK' : 0 < (K k b:ℝ) := by rw [hK]; positivity
  have hQ : (Q a:ℝ) = 20*(256-a) := by
    unfold Q
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hu : u ≤ 1 := by linarith [show (b:ℝ) ≤ 256 by exact_mod_cast hb]
  have hx : 0 ≤ (1-u)/max (k:ℝ) 1 := div_nonneg (by linarith) (by positivity)
  have he : (1-u)/max (k:ℝ) 1 / H k u ≤ (Q a:ℝ)/K k b := by
    refine (div_le_div_of_nonneg_left hx (by positivity) h₀).trans ?_
    rw [hK,hQ,div_div_eq_mul_div]
    field_simp
    linarith
  rw [error_poly hH,← poly_acc hK']
  have hx' := div_nonneg hx hH.le
  refine div_le_div₀ (poly_nonneg k (hx'.trans he)) (poly_mono k hx' he) (by positivity) ?_
  gcongr

private theorem cell (hk : k ≤ 8) (ha : a ≤ b) (hb : b ≤ 256)
    (hu : 0 ≤ u) (hu' : u ≤ 1-(k:ℝ)*(1/6-4/80))
    (hl : (a:ℝ) ≤ 256*u) (hh : 256*u ≤ b)
    (ok : test k a b = true) :
    81/80*(5/4)*(u/4)^2*errorSum k u < 1/4 := by
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with hskip | hyes
  · have h : (256:ℝ)*60 < 60*a+256*7*k := by exact_mod_cast hskip
    linarith
  have hpos : 0 < (N k b:ℝ) := by
    rw [endpoint _ _ hk hb]
    linarith only [show (k:ℝ) ≤ 8 by exact_mod_cast hk,show (b:ℝ) ≤ 256 by exact_mod_cast hb]
  have hK : 0 < (K k b:ℝ) := by unfold K; push_cast; positivity
  have hmem : (81:ℝ)*b^2*5120^3*acc k a b (k+1) <
      32*1024^2*(N k b:ℝ)^3 * (K k b:ℝ)^k := by exact_mod_cast hyes
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cell_bound hk ha hb hl hh hpos)
    (by positivity : (0:ℝ) ≤ 81/80*(5/4)*(u/4)^2)) ?_
  have hc : u/4 ≤ (b:ℝ)/1024 := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)) (by positivity)) ?_
  field_simp
  linarith only [hmem]

private theorem check_sound (hk : k ≤ 8) (hu : 0 ≤ u) (hu' : u ≤ 1-(k:ℝ)*(1/6-4/80))
    (depth : ℕ) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ 256) (hl : (a:ℝ) ≤ 256*u)
    (hh : 256*u ≤ b) (ok : check k depth a b = true) :
    81/80*(5/4)*(u/4)^2*errorSum k u < 1/4 := by
  induction depth generalizing a b with
  | zero => exact cell hk ha hb hu hu' hl hh ok
  | succ t ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with accept | ⟨left,right⟩
    · exact cell hk ha hb hu hu' hl hh accept
    rcases le_total (256*u) (↑((a+b)/2:ℕ):ℝ) with h | h
    · exact ih _ _ (by omega) (by omega) hl h left
    · exact ih _ _ (by omega) hb h hh right

end ErrorCheck

theorem errorSum_lt {k : ℕ} (hk : k ≤ 8) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 1-(k:ℝ)*(1/6-4/80)) :
    81/80*(5/4)*(u/4)^2*errorSum k u < 1/4 := by
  exact ErrorCheck.check_sound hk hu hu' 8 0 256 (by decide) le_rfl
    (by norm_num; positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    (ErrorCheck.checked ⟨k,by omega⟩)

end
end Borcea.Far
