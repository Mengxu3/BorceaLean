import Borcea.AngleConfig
import Borcea.SmallBounds

/-! # Identities for the reflected reciprocals -/
namespace Borcea.Small.Angle
open Polynomial Finset
variable {m : ℕ} (r : Residual m)

theorem reciprocal_first :
    ∑ i, reciprocal8 r.a r.w i = 2*∑ i, reciprocal8 r.a r.y i := by
  have h := reciprocal_sum r.positive_degree r.factors (primitive_difference_ne r.closed)
  have he (z : ℂ) : z-(r.a:ℂ) = -((r.a:ℂ)-z) := by ring
  simp only [he,inv_neg,Finset.sum_neg_distrib, mul_neg,neg_inj] at h
  exact h

theorem reciprocal_centroid :
    ((m:ℂ)+1)*(∑ i,(reciprocal8 r.a r.w i)⁻¹) =
      (m:ℂ)*∑ i,(reciprocal8 r.a r.y i)⁻¹ := by
  have h := critical_centroid_mul8 r.positive_degree _ _ _ r.factors
  simp only [reciprocal8,inv_inv,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination -h

private theorem product_identity :
    (∏ i, ((r.a:ℂ)-r.y i)) = ((m:ℂ)+1) * ∏ i, ((r.a:ℂ)-r.w i) := by
  have h := congrArg (Polynomial.eval (r.a:ℂ)) r.factors
  rw [derivative_at_target] at h
  simpa [eval_prod] using h

theorem reciprocal_log (hy : ∀ i, 1 ≤ ‖(r.a:ℂ)-r.y i‖) :
    (∑ i, Real.log ‖reciprocal8 r.a r.w i‖) -
      (∑ i, Real.log ‖reciprocal8 r.a r.y i‖) = Real.log ((m:ℝ)+1) := by
  have h := congrArg norm (product_identity r)
  have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  rw [norm_prod,norm_mul,hn,norm_prod] at h
  have hy' (i : Fin m) (_ : i ∈ univ) := (lt_of_lt_of_le zero_lt_one (hy i)).ne'
  have hw' (i : Fin m) (_ : i ∈ univ) := (lt_of_lt_of_le zero_lt_one (r.closed i)).ne'
  have ht := congrArg Real.log h
  rw [Real.log_prod _ _ hy', Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hw'),
    Real.log_prod _ _ hw'] at ht
  simp only [reciprocal8,norm_inv,Real.log_inv,Finset.sum_neg_distrib]
  linarith only [ht]

private theorem rebase (v : Fin m → ℂ) (hv : ∀ i, 1 ≤ ‖(r.a:ℂ)-v i‖) (z : ℂ) :
    ∏ i, ((r.a:ℂ)-z-v i) =
      (∏ i, ((r.a:ℂ)-v i)) * (∏ i, (1-z*reciprocal8 r.a v i)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reciprocal8,mul_sub,mul_one,mul_left_comm,mul_inv_cancel₀ (primitive_difference_ne hv i)]
  ring

theorem reciprocal_identity (hy : ∀ i, 1 ≤ ‖(r.a:ℂ)-r.y i‖) (z : ℂ) (hz : ‖z‖ < 1) :
    (∏ i, (1-z*reciprocal8 r.a r.w i)) =
      (1-z*∑ i,reciprocal8 r.a r.y i/(1-z*reciprocal8 r.a r.y i))*
        (∏ i, (1-z*reciprocal8 r.a r.y i)) := by
  let x := reciprocal8 r.a r.y
  let D := ∏ i, ((r.a:ℂ)-r.y i)
  let G := ∏ i, ((r.a:ℂ)-z-r.y i)
  let S := ∑ i, x i/(1-z*x i)
  have hSG : S * G = ∑ i, ∏ j ∈ univ.erase i, ((r.a:ℂ)-z-r.y j) := by
    rw [show S = _ from rfl,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : G = ((r.a:ℂ)-z-r.y i) *
        ∏ j ∈ univ.erase i, ((r.a:ℂ)-z-r.y j) :=
      (Finset.mul_prod_erase _ (fun j => (r.a:ℂ)-z-r.y j) (mem_univ i)).symm
    have hn : 1-z*x i ≠ 0 := by
      have hb : ‖z*x i‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (primitive_reciprocal_le hy i)).trans_lt hz
      intro he
      rw [← sub_eq_zero.mp he,norm_one] at hb
      exact (lt_irrefl _ hb)
    have hc : x i/(1-z*x i)*((r.a:ℂ)-z-r.y i) = 1 := by
      rw [div_mul_eq_mul_div,div_eq_iff hn,one_mul]
      have ho : x i * ((r.a:ℂ)-r.y i) = 1 := inv_mul_cancel₀ (primitive_difference_ne hy i)
      linear_combination ho
    rw [hg,← mul_assoc,hc,one_mul]
  have hh := congrArg (Polynomial.eval ((r.a:ℂ)-z)) r.factors
  simp only [targetPolynomial, derivative_mul, derivative_X_sub_C,
    derivative_finset_linear8B, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_prod, eval_finset_sum, one_mul, sub_right_comm (r.a:ℂ) z (r.a:ℂ),
    sub_self,zero_sub] at hh
  have hw : ((m:ℂ)+1) * (∏ i, ((r.a:ℂ)-z-r.w i)) =
      D * ∏ i, (1-z*reciprocal8 r.a r.w i) := by
    rw [rebase r _ r.closed,← mul_assoc,← product_identity]
  rw [← hSG,hw] at hh
  have hy' : G = D * (∏ i, (1-z*x i)) := rebase r _ hy z
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => primitive_difference_ne hy i
  apply mul_left_cancel₀ hD
  rw [← hh]
  change G + -z*(S*G) = D*((1-z*S)*(∏ i, (1-z*x i)))
  rw [hy']
  ring

end Borcea.Small.Angle
