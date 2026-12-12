import Borcea.ExteriorBCode
import Borcea.ExteriorLogScalar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Rational two-sided bounds for the exterior logarithm -/
namespace Borcea.Exterior
noncomputable section

private theorem sum_cast (z : ℚ) (n : ℕ) :
    (bSum z n:ℝ) =
      ∑ j ∈ Finset.range n, (2:ℝ)*(1/(2*(j:ℝ)+1))*(z:ℝ)^(2*j+1) := by
  induction n with
  | zero => simp [bSum]
  | succ n ih =>
    rw [bSum,Finset.sum_range_succ,Rat.cast_add,ih]
    push_cast
    rfl

private theorem remainder (x : ℝ) (hx : 0 ≤ x) :
    let z := x/(x+2)
    let s := ∑ j ∈ Finset.range 8, (2:ℝ)*(1/(2*(j:ℝ)+1))*z^(2*j+1)
    s ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ s+2*(1/17)*z^17/(1-z^2) := by
  intro z s
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : 0 < x+2)).mpr (by linarith)
  have ht : HasSum (fun j : ℕ =>
      (2:ℝ)*(1/(2*((j+8:ℕ):ℝ)+1))*z^(2*(j+8)+1)) (Real.log (1+x)-s) :=
    (hasSum_nat_add_iff' 8).mpr (Real.hasSum_log_one_add hx)
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (by nlinarith : z^2 < 1)).mul_left (2*(1/17)*z^17)
  have hh (j : ℕ) : (2:ℝ)*(1/(2*((j+8:ℕ):ℝ)+1))*z^(2*(j+8)+1) ≤
      2*(1/17)*z^17*(z^2)^j := by
    rw [show 2*(j+8)+1 = 17 + 2*j by omega,pow_add,pow_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j])
  have he := hasSum_le hh ht hg
  have hl : 0 ≤ Real.log (1+x)-s := hasSum_le (fun _ => by positivity) hasSum_zero ht
  rw [← div_eq_mul_inv] at he
  constructor <;> linarith only [hl,he]

private theorem both {y t : ℚ} (hy : 0 ≤ y) (ht : 0 ≤ t) (h : t*y < 1) :
    (blo y t:ℝ) ≤ b (t:ℝ) (y:ℝ) ∧ b (t:ℝ) (y:ℝ) ≤ (bhi y t:ℝ) := by
  have hx : 0 ≤ bArg y t := mul_nonneg (div_nonneg hy (sub_nonneg.mpr h.le)) (by positivity)
  have he := remainder (bArg y t) (Rat.cast_nonneg.mpr hx)
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold blo bhi b k
  simp only [Rat.cast_div,Rat.cast_add,sum_cast]
  unfold bZ bArg
  unfold bArg at he
  push_cast at he ⊢
  exact ⟨div_le_div_of_nonneg_right he.1 (by positivity),
    div_le_div_of_nonneg_right he.2 (by positivity)⟩

theorem blo_sound {y t : ℚ} (hy : 0 ≤ y) (ht : 0 ≤ t) (h : t*y < 1) :
    (blo y t:ℝ) ≤ b (t:ℝ) (y:ℝ) := (both hy ht h).1

theorem bhi_sound {y t : ℚ} (hy : 0 ≤ y) (ht : 0 ≤ t) (h : t*y < 1) :
    b (t:ℝ) (y:ℝ) ≤ (bhi y t:ℝ) := (both hy ht h).2
end
end Borcea.Exterior
