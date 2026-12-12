import Borcea.FarOrigin

/-!
# Scalar bound for the connector in §4

Replace the two leading factors by 2 each and the last base by
2(h+8). The resulting expression decreases for h ≥ 72.
-/

namespace Borcea
noncomputable section
variable {m h k : ℕ}

private theorem connector_decay (hh : 72 ≤ h) :
    4 * (1/4:ℝ)^(h+1) * (2*((h:ℝ)+8))^8 < 1/10000 := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hr : (72:ℝ) ≤ h := by exact_mod_cast hh
    have hb : (2*((h:ℝ)+1+8))^8 ≤ 4*(2*((h:ℝ)+8))^8 := by
      have hv : 2*((h:ℝ)+1+8) ≤ 81/80 * (2*((h:ℝ)+8)) := by linarith
      refine (pow_le_pow_left₀ (by positivity) hv 8).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [Nat.cast_succ, pow_succ (1/4:ℝ) (h+1)]
    refine lt_of_le_of_lt ?_ ih
    refine (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ 4 * ((1/4:ℝ)^(h+1) * (1/4)))).trans ?_
    apply le_of_eq; ring

theorem farC_large (hm : 80 ≤ m) (hk : k ≤ 8) (hs : k+h=m) :
    ((m:ℝ)+1)/(m-7)*(1/4)^(h+1)*(4/3)*((4/3)*(m+1/4))^k < 1/10000 := by
  have hr : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (m:ℝ) ≤ h+8 := by exact_mod_cast (show m ≤ h+8 by omega)
  have hp : 0 < (m:ℝ)-7 := by linarith
  have ha : ((m:ℝ)+1)/(m-7) ≤ 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have hb : ((4/3:ℝ)*(m+1/4))^k ≤ (2*((h:ℝ)+8))^8 := by
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (4/3:ℝ)*(m+1/4) ≤
      2*((h:ℝ)+8)) k).trans (pow_le_pow_right₀ (by linarith) hk)
  refine lt_of_le_of_lt (mul_le_mul ?_ hb (by positivity) (by positivity))
    (connector_decay (by omega : 72 ≤ h))
  have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ (1/4:ℝ)^(h+1) by positivity)
  linarith only [hh, show 0 ≤ (1/4:ℝ)^(h+1) by positivity]

/-- A direct estimate for the connector whenever the separator is four. -/
theorem farC_of_bounds (hm : 80 ≤ m) (hk : k ≤ 8) (hs : k+h=m)
    {ρ W δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/4) (hW : 0 ≤ W)
    (hW' : W ≤ (m:ℝ)) (hδ : 3/4 ≤ δ) :
    ((m:ℝ)+1)*ρ^(h+1)/(((h:ℝ)+1)*δ)*(max W ((W+ρ)/δ))^k < 1/10000 := by
  have hr : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (m:ℝ) ≤ h+8 := by exact_mod_cast (show m ≤ h+8 by omega)
  have hp : 0 < (m:ℝ)-7 := by linarith
  have hd : 0 < δ := by linarith
  have hw : max W ((W+ρ)/δ) ≤ (4/3)*((m:ℝ)+1/4) := by
    refine max_le (by linarith) ?_
    apply le_trans (div_le_div_of_nonneg_left (add_nonneg hW hρ) (by norm_num) hδ)
    linarith
  refine lt_of_le_of_lt (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hw k)
    (by positivity) (by positivity)) (farC_large hm hk hs)
  have hy : ((m:ℝ)-7)*(3/4) ≤ ((h:ℝ)+1)*δ :=
    mul_le_mul (by linarith) hδ (by norm_num) (by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρ' (h+1))
    (show 0 ≤ (m:ℝ)+1 by positivity)) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hy).trans ?_
  apply le_of_eq
  field_simp

end
end Borcea
