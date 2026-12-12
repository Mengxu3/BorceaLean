import Borcea.CentralExpCode
import Borcea.NearExp

/-! The degree-seven Taylor polynomial approximating the reciprocal
exponential. Its coefficients in powers of 1+x are all nonnegative. -/
namespace Borcea.Central
open Real Set

private def P (z : ℝ) : ℝ :=
  (1+z)^7+21*(1+z)^5+70*(1+z)^4+315*(1+z)^3+924*(1+z)^2+1855*(1+z)+1854

set_option maxHeartbeats 600000 in
private theorem aux_deriv (x : ℝ) :
    HasDerivAt (fun z => P z*exp (-z)) (-x^7*exp (-x)) x := by
  have h := (hasDerivAt_id' x).const_add 1
  have h₁ := (h.pow 7).add ((h.pow 5).const_mul 21)
  have h₂ := (h₁.add ((h.pow 4).const_mul 70)).add ((h.pow 3).const_mul 315)
  have h₃ := (h₂.add ((h.pow 2).const_mul 924)).add (h.const_mul 1855)
  have hh := (h₃.add_const 1854).mul (hasDerivAt_id' x).neg.exp
  unfold P
  convert hh using 1
  simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  ring

private theorem exp_septic (z : ℝ) : P z ≤ 5040*exp z := by
  let f := fun z : ℝ => P z*exp (-z)
  have hc : Differentiable ℝ f := fun x => (aux_deriv x).differentiableAt
  have he : f z ≤ f 0 := by
    rcases le_total z 0 with hz|hz
    · have hh : MonotoneOn f (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuous.continuousOn hc.differentiableOn
        intro x hx
        unfold f
        rw [(aux_deriv x).deriv,show -x^7 = (-x)^7 by ring]
        have ht := neg_nonneg.mpr (mem_Iic.mp (interior_subset hx))
        positivity
      exact hh (mem_Iic.mpr hz) (mem_Iic.mpr le_rfl) hz
    · have hh : AntitoneOn f (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuous.continuousOn hc.differentiableOn
        intro x hx
        have ht : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        unfold f
        rw [(aux_deriv x).deriv,neg_mul]
        exact neg_nonpos.mpr (by positivity)
      exact hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  have hz : f 0 = 5040 := by norm_num [f,P]
  rw [hz] at he
  unfold f at he
  rwa [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he

private theorem poly_pos {D : ℕ} (hd : 0 < D) (X : ℕ) : 0 < expPoly D X := by
  unfold expPoly
  positivity

set_option maxHeartbeats 500000 in
private theorem scaled_poly {D X : ℕ} {z : ℝ} (he : (X:ℝ) = D*(1+z)) :
    (expPoly D X:ℝ) = (D:ℝ)^7 * P z := by
  unfold expPoly P
  push_cast
  rw [he]
  ring

private theorem exp_approx {D X : ℕ} {z : ℝ} (hd : 0 < D)
    (he : (X:ℝ) = D*(1+z)) :
    exp (-32*z) ≤ (5040*(D:ℝ)^7)^32 / (expPoly D X:ℝ)^32 := by
  have hp : 0 < (expPoly D X:ℝ) := by exact_mod_cast poly_pos hd X
  have hl : exp (-z) ≤ 5040*(D:ℝ)^7/(expPoly D X:ℝ) := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) hp,scaled_poly he]
    linarith only [mul_le_mul_of_nonneg_left (exp_septic z) (by positivity : 0 ≤ (D:ℝ)^7)]
  rw [← div_pow,show (-32:ℝ)*z=(32:ℕ)*(-z) by push_cast;ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hl _

private theorem exp_round (D X : ℕ) (hd : 0 < D) :
    (5040*(D:ℝ)^7)^32 / (expPoly D X:ℝ)^32 ≤
    ((10000000000*(5040*D^7)^32/(expPoly D X)^32+1:ℕ):ℝ)/10000000000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10000000000),mul_comm,← mul_div_assoc]
  have hu := Near.div_upper (10000000000*(5040*D^7)^32) ((expPoly D X)^32)
    (pow_pos (poly_pos hd X) _)
  push_cast at hu ⊢
  exact hu

theorem expUp_bound {p n : ℕ} {x : ℝ} (hp : p ≤ n+320000000000)
    (hx : x ≤ ((p:ℝ)-n)/10000000000) :
    exp x ≤ (expUp p n:ℝ)/10000000000 := by
  let D : ℕ := 320000000000
  let X := D+n-p
  have hd : 0 < D := by decide
  have he : p ≤ D+n := by unfold D; omega
  have hX : (X:ℝ) = (D:ℝ)*(1+((n:ℝ)-p)/D) := by
    unfold X
    rw [Nat.cast_sub he,Nat.cast_add]
    field_simp
    ring
  have hl := exp_approx hd hX
  rw [show (-32:ℝ)*(((n:ℝ)-p)/D) = ((p:ℝ)-n)/10000000000 by
    unfold D; push_cast; ring] at hl
  exact (exp_le_exp.mpr hx).trans (hl.trans (exp_round D X hd))

theorem negExp_bound {n : ℕ} {x : ℝ} (hx : (n:ℝ)/10000000000 ≤ x) :
    exp (-x) ≤ (expUp 0 n:ℝ)/10000000000 :=
  expUp_bound (Nat.zero_le _) (by rw [Nat.cast_zero];linarith only [hx])

end Borcea.Central
