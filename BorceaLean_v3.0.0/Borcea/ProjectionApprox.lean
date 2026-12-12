import Borcea.Projection
import Borcea.CosBounds

/-!
# Directed rational approximations

Repeated halving reduces a cosine to the global sixth-degree minorant.
Doubling with a nonnegative lower bound is valid up to π. Exponentials
use repeated squaring of the tangent lower bound. Each step rounds
down, and an upper bound uses a positive lower bound at the opposite
argument. This avoids transcendental tables and floating-point arithmetic.
-/

namespace Borcea.Projection

def down (x : ℚ) : ℚ := (⌊x * 10^42⌋:ℚ) / 10^42

theorem down_le (x : ℚ) : (down x:ℝ) ≤ (x:ℝ) := by
  apply Rat.cast_le.mpr
  rw [down,div_le_iff₀ (by norm_num : (0:ℚ)<10^42)]
  exact Int.floor_le _

def cosSteps : ℕ → ℚ → ℚ
  | 0, x => down (1-x^2/2+x^4/24-x^6/720)
  | n+1, x => down (2*(max 0 (cosSteps n (x/2)))^2-1)

theorem cosSteps_le (n : ℕ) (x : ℚ) (hx : 0 ≤ (x:ℝ)) (hp : (x:ℝ) ≤ Real.pi) :
    (cosSteps n x:ℝ) ≤ Real.cos x := by
  induction n generalizing x with
  | zero =>
    rw [cosSteps]
    refine (down_le _).trans ?_
    push_cast
    exact Borcea.Small.cos_sextic hx
  | succ n ih =>
    rw [cosSteps]
    refine (down_le _).trans ?_
    have hhalf : ((x/2:ℚ):ℝ) = (x:ℝ)/2 := by push_cast; rfl
    have hcos : 0 ≤ Real.cos ((x:ℝ)/2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
    have hh := ih (x/2) (by rw [hhalf]; linarith) (by rw [hhalf]; linarith [Real.pi_pos])
    rw [hhalf] at hh
    have h := pow_le_pow_left₀ (le_max_left _ _) (max_le hcos hh) 2
    have he := Real.cos_two_mul ((x:ℝ)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    push_cast
    linarith only [he,h]

def cosine (b : ℚ) : ℚ :=
  if 0 ≤ b ∧ b ≤ 314/100 then cosSteps 9 b else -1

theorem cosine_bound (b : ℚ) : Cosine b (cosine b) := by
  unfold cosine
  split
  next hb =>
    have hp : (b:ℝ) ≤ Real.pi := by
      have hh : (b:ℝ) ≤ 314/100 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hb.2
      linarith [Real.pi_gt_d4]
    exact Cosine.of_le_pi hp (cosSteps_le _ _ (by exact_mod_cast hb.1) hp)
  next => exact Cosine.of_le_neg_one (by norm_num)

def expSteps : ℕ → ℚ → ℚ
  | 0, x => down (x+1)
  | n+1, x => down ((max 0 (expSteps n (x/2)))^2)

theorem expSteps_le (n : ℕ) (x : ℚ) : (expSteps n x:ℝ) ≤ Real.exp x := by
  induction n generalizing x with
  | zero =>
    rw [expSteps]
    refine (down_le _).trans ?_
    push_cast
    exact Real.add_one_le_exp _
  | succ n ih =>
    rw [expSteps]
    refine (down_le _).trans ?_
    have hh := ih (x/2)
    rw [show ((x/2:ℚ):ℝ) = (x:ℝ)/2 by push_cast; rfl] at hh
    have h := pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.exp_pos _).le hh) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at h
    push_cast
    exact h

def expLow (x : ℚ) : ℚ := max 0 (expSteps 60 x)

theorem expLow_le (x : ℚ) : (expLow x:ℝ) ≤ Real.exp x := by
  unfold expLow
  push_cast
  exact max_le (Real.exp_pos _).le (expSteps_le _ _)

/-- Clip by an independent modulus cap even if the reciprocal would be
undefined after rounding. -/
def expCap (x M : ℚ) : ℚ :=
  if 0 < expLow (-x) then min M (expLow (-x))⁻¹ else M

theorem le_expCap (x M : ℚ) : min (M:ℝ) (Real.exp x) ≤ (expCap x M:ℝ) := by
  unfold expCap
  split
  next h =>
    have hpos : 0 < (expLow (-x):ℝ) := by exact_mod_cast h
    have hh := expLow_le (-x)
    rw [Rat.cast_neg,Real.exp_neg] at hh
    have hu := one_div_le_one_div_of_le hpos hh
    simp only [one_div,inv_inv] at hu
    push_cast
    exact min_le_min le_rfl hu
  next => exact min_le_left _ _

end Borcea.Projection
