import Borcea.IntegralPolarization
import Borcea.Polar
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The integral with h coincident factors in Section 4
-/
open Polynomial Finset
namespace Borcea.Far
noncomputable section

def B (h : ℕ) {k : ℕ} (z : Fin k → ℂ) :=
  ((h:ℂ)+1) * (∫ t in (0:ℝ)..1, (1-(t:ℂ))^h * ∏ i, (1-(t:ℂ)*z i))

def b (h k j : ℕ) : ℂ :=
  (-1:ℂ)^j * (k.choose j:ℂ) / ((h+1+j).choose j:ℂ)

def diag (h k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (k+1), C (b h k j)*X^j

@[simp] theorem b_zero (h k : ℕ) : b h k 0 = 1 := by simp [b]

theorem b_succ (h : ℕ) {k j : ℕ} (hj : j < k) :
    b h k (j+1) = -b h k j * ((k:ℂ)-j) / ((h:ℂ)+2+j) := by
  have h₁ : (k.choose (j+1):ℂ)*((j:ℂ)+1) = (k.choose j:ℂ)*((k:ℂ)-j) := by
    have e := congrArg (Nat.cast (R := ℂ)) (Nat.choose_succ_right_eq k j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one] at e
    exact e
  have h₂ : ((h:ℂ)+2+j) * ((h+1+j).choose j:ℂ) =
      ((h+1+(j+1)).choose (j+1):ℂ)*((j:ℂ)+1) := by
    rw [show h+1+(j+1) = (h+1+j).succ by omega,
      show (h:ℂ)+2+j = (((h+1+j).succ:ℕ):ℂ) by push_cast; ring]
    exact_mod_cast Nat.succ_mul_choose_eq (h+1+j) j
  have h₃ : ((h+1+j).choose j:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ h+1+j)).ne'
  have h₄ : ((h+1+(j+1)).choose (j+1):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j+1 ≤ h+1+(j+1))).ne'
  have h₅ : (h:ℂ)+2+j ≠ 0 := by exact_mod_cast (by omega : h+2+j ≠ 0)
  unfold b
  rw [pow_succ]
  field_simp
  linear_combination
    -((h+1+(j+1)).choose (j+1):ℂ) * h₁ -
      (k.choose (j+1):ℂ) * h₂

theorem diag_eval (h k : ℕ) (z : ℂ) :
    (diag h k).eval z = ∑ j ∈ range (k+1), b h k j*z^j := by
  simp [diag, Polynomial.eval_finset_sum]

theorem diag_degree (h k : ℕ) : (diag h k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j hj
  exact natDegree_mul_le.trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end
end Borcea.Far
