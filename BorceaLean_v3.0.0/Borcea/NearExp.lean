import Borcea.NearEngine
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A fast integer upper bound for real exponentials.
The cubic Taylor minorant is valid on the whole real line. Writing
it in terms of 1+x makes the final calculation subtraction-free. -/
namespace Borcea.Near
open Real Set

theorem div_upper (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ ((n/d+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le.trans_eq (Nat.mul_comm _ _)

theorem exp_cubic (z : ℝ) : 2+3*(1+z)+(1+z)^3 ≤ 6*exp z := by
  let f (t : ℝ) := (2+3*(1+t)+(1+t)^3)*exp (-t)
  have hf (t : ℝ) : HasDerivAt f (-t^3*exp (-t)) t := by
    have hh := (hasDerivAt_id' t).const_add 1
    have h := (((hh.const_mul 3).const_add 2).add (hh.pow 3)).mul
      (hasDerivAt_id' t).neg.exp
    unfold f
    convert h using 1
    simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  have he : f z ≤ f 0 := by
    rcases le_total z 0 with hz|hz
    · have hh : MonotoneOn f (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) (by unfold f; fun_prop)
          (by unfold f; fun_prop)
        intro x hx
        rw [(hf x).deriv,show -x^3 = (-x)^3 by ring]
        have ht := neg_nonneg.mpr (mem_Iic.mp (interior_subset hx))
        positivity
      exact hh (mem_Iic.mpr hz) (mem_Iic.mpr le_rfl) hz
    · have hh : AntitoneOn f (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop)
          (by unfold f; fun_prop)
        intro x hx
        have ht : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        rw [(hf x).deriv,neg_mul]
        exact neg_nonpos.mpr (by positivity)
      exact hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  unfold f at he
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at he
  norm_num at he
  linarith only [he]

private theorem exp_approx {D X z : ℝ} (hd : 0 < D) (hx : 0 ≤ X)
    (he : X = D*(1+z)) :
    exp (-16*z) ≤ (6*D^3)^16 / (2*D^3+3*X*D^2+X^3)^16 := by
  have hl : exp (-z) ≤ (6*D^3)/(2*D^3+3*X*D^2+X^3) := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity), he]
    linarith only [mul_le_mul_of_nonneg_left (exp_cubic z) (by positivity : 0 ≤ D^3)]
  rw [← div_pow,show (-16:ℝ)*z=(16:ℕ)*(-z) by push_cast;ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hl _

private theorem exp_approx_nat (D X : ℕ) (hd : 0 < D) :
    (6*(D:ℝ)^3)^16 / (2*(D:ℝ)^3+3*X*(D:ℝ)^2+(X:ℝ)^3)^16 ≤
    ((1000000000*(6*D^3)^16/(2*D^3+3*X*D^2+X^3)^16+1:ℕ):ℝ)/1000000000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000),mul_comm,← mul_div_assoc]
  have hu := div_upper (1000000000*(6*D^3)^16) ((2*D^3+3*X*D^2+X^3)^16) (by positivity)
  push_cast at hu ⊢
  exact hu

theorem exp_hi_bound {p n : ℕ} (hh : p ≤ n + 3000000000) :
    Real.exp (((p:ℝ)-n)/1000000000) ≤ (exp_hi p n:ℝ)/1000000000 := by
  let D : ℕ := 16000000000
  let X := D+n-p
  have hd : 0 < D := by decide
  have he : p ≤ D+n := by unfold D; omega
  have hX : (X:ℝ) = (D:ℝ)*(1+((n:ℝ)-p)/D) := by
    unfold X
    rw [Nat.cast_sub he,Nat.cast_add]
    field_simp
    ring
  have hl := exp_approx (by exact_mod_cast hd : 0 < (D:ℝ)) (Nat.cast_nonneg X) hX
  rw [show (-16:ℝ)*(((n:ℝ)-p)/D) = ((p:ℝ)-n)/1000000000 by
    unfold D; push_cast; ring] at hl
  exact hl.trans (exp_approx_nat D X hd)

end Borcea.Near
