import Borcea.QuarticNearest

/-! Three reciprocal radii, their first moment and the Schur inequality.
No strict inequality is imposed on a critical distance. -/
namespace Borcea.Small.Quartic
open scoped ComplexConjugate
open Polynomial

theorem cubic_schur (t u v : ℂ) (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖t+u+v-conj (t*u+t*v+u*v)*(t*u*v)‖ ≤ 2*(1-‖t*u*v‖^2) := by
  have sq (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have aux (x y z : ℂ) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖x * (1-conj (y*z)*(y*z))‖ ≤ (1+‖x‖^2)/2 * (1-‖y‖^2*‖z‖^2) := by
    have he : conj (y*z)*(y*z) = ((‖y‖^2*‖z‖^2:ℝ):ℂ) := by
      rw [← mul_pow, ← norm_mul, ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    have hn : 0 ≤ 1-‖y‖^2*‖z‖^2 := by nlinarith [mul_nonneg (sq y hy) (sq_nonneg ‖z‖),sq z hz]
    rw [norm_mul,he,← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-‖x‖)]) hn
  rw [show t+u+v-conj (t*u+t*v+u*v)*(t*u*v) =
      t*(1-conj (u*v)*(u*v))+u*(1-conj (t*v)*(t*v))+v*(1-conj (t*u)*(t*u)) by
        simp only [map_add,map_mul]; ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (aux t u v hu hv) (aux u t v ht hv)))
    (aux v t u ht hu)).trans ?_
  simp only [norm_mul,mul_pow]
  linarith only [mul_nonneg (mul_nonneg (sq t ht) (sq u hu)) (sq v hv)]

private theorem schur_identity (x y z : ℂ) :
    2*(x+y+z) - conj (3*(x*y+x*z+y*z)) * (4*x*y*z) =
      2*(x*(1-6*(‖y‖:ℂ)^2*(‖z‖:ℂ)^2) + y*(1-6*(‖x‖:ℂ)^2*(‖z‖:ℂ)^2) +
         z*(1-6*(‖x‖:ℂ)^2*(‖y‖:ℂ)^2)) := by
  have he (t : ℂ) : (‖t‖:ℂ)^2 = conj t * t := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [he,he,he]
  simp only [map_add,map_mul,map_ofNat]
  ring

structure Data (x y z : ℂ) : Prop where
  ux : 1/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 1
  uy : 1/4 ≤ ‖y‖ ∧ ‖y‖ ≤ 1
  uz : 1/4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
  cost : ‖x⁻¹-z⁻¹‖+‖y⁻¹‖ ≤ 4
  cost' : ‖y⁻¹-x⁻¹‖+‖z⁻¹‖ ≤ 4
  cost'' : ‖z⁻¹-y⁻¹‖+‖x⁻¹‖ ≤ 4
  sum : 7/6 ≤ ‖x‖+‖y‖+‖z‖
  prod : 4*‖x‖*‖y‖*‖z‖ ≤ 1
  mean : ‖x+y+z‖ ≤ 57/40
  schur : ‖x*(1-6*(‖y‖:ℂ)^2*(‖z‖:ℂ)^2) + y*(1-6*(‖x‖:ℂ)^2*(‖z‖:ℂ)^2) +
         z*(1-6*(‖x‖:ℂ)^2*(‖y‖:ℂ)^2)‖ ≤ 1-(4*‖x‖*‖y‖*‖z‖)^2

theorem Data.cycle {x y z : ℂ} (d : Data x y z) : Data y z x := by
  refine ⟨d.uy,d.uz,d.ux,d.cost',d.cost'',d.cost,?_,?_,?_,?_⟩
  · linarith only [d.sum]
  · linarith only [d.prod]
  · simpa only [add_assoc,add_left_comm,add_comm] using d.mean
  · simpa only [mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using d.schur

private theorem schur_bound (x y z t u v : ℂ) (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (he : ∀ b : ℂ, (b-t)*(b-u)*(b-v) =
      4*((b-x)*(b-y)*(b-z)) - b*((b-y)*(b-z)+(b-x)*(b-z)+(b-x)*(b-y))) :
    4*‖x‖*‖y‖*‖z‖ ≤ 1 ∧
    ‖x*(1-6*(‖y‖:ℂ)^2*(‖z‖:ℂ)^2)+y*(1-6*(‖x‖:ℂ)^2*(‖z‖:ℂ)^2)+
      z*(1-6*(‖x‖:ℂ)^2*(‖y‖:ℂ)^2)‖ ≤ 1-(4*‖x‖*‖y‖*‖z‖)^2 := by
  have e₁ : t+u+v = 2*(x+y+z) := by linear_combination he 0 - (he 1 + he (-1))/2
  have e₂ : t*u+t*v+u*v = 3*(x*y+x*z+y*z) := by linear_combination (he 1 - he (-1))/2
  have e₃ : t*u*v = 4*x*y*z := by linear_combination -he 0
  have hp : ‖t*u*v‖ = 4*‖x‖*‖y‖*‖z‖ := by rw [e₃,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  constructor
  · rw [← hp,norm_mul,norm_mul]
    exact mul_le_one₀ (mul_le_one₀ ht (norm_nonneg _) hu) (norm_nonneg _) hv
  · have hs := cubic_schur t u v ht hu hv
    rw [hp,e₁,e₂,e₃,schur_identity,norm_mul,Complex.norm_ofNat] at hs
    exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp hs

open private Borcea.Small.Angle.root_lower Borcea.Small.Angle.root_upper from Borcea.AngleConfigProof

set_option maxHeartbeats 900000 in
theorem necessary (r : Residual 3) : ∃ x y z : ℂ, Data x y z := by
  let x := fun i => (r.y i-(r.a:ℂ))⁻¹
  let t := fun i => (r.w i-(r.a:ℂ))⁻¹
  have hu := Borcea.Small.Angle.root_lower r (by decide)
  have hx (i : Fin 3) : 1/4 ≤ ‖x i‖ ∧ ‖x i‖ ≤ 1 := by
    unfold x
    rw [norm_inv,norm_sub_rev]
    have h := Borcea.Small.Angle.root_upper r i
    norm_num at h
    exact ⟨by rw [one_div]; exact inv_anti₀ (zero_lt_one.trans_le (hu i)) h,
      inv_le_one_of_one_le₀ (hu i)⟩
  have ht (i : Fin 3) : ‖t i‖ ≤ 1 := by
    unfold t
    rw [norm_inv,norm_sub_rev]
    exact inv_le_one_of_one_le₀ (r.closed i)
  obtain ⟨hp,hs⟩ := schur_bound (x 0) (x 1) (x 2) (t 0) (t 1) (t 2) (ht 0) (ht 1) (ht 2) (by
    intro b
    have h := congrArg (Polynomial.eval b) (reciprocal_polynomial r.factors (primitive_difference_ne r.closed))
    simp [Fin.prod_univ_succ, Polynomial.derivative_mul] at h
    unfold x t
    linear_combination h)
  have hb := r.budget
  simp only [totalBudget,otherBudget,sub_zero,Fin.sum_univ_three,Nat.cast_ofNat] at hb
  refine ⟨x 0,x 1,x 2,hx 0,hx 1,hx 2,?_,?_,?_,?_,hp,?_,hs⟩
  · simp only [x,inv_inv,sub_sub_sub_cancel_right]
    linarith only [hb,norm_sub_le (r.y 0) (r.y 2),norm_sub_le (r.y 1) (r.a:ℂ)]
  · simp only [x,inv_inv,sub_sub_sub_cancel_right]
    linarith only [hb,norm_sub_le (r.y 1) (r.y 0),norm_sub_le (r.y 2) (r.a:ℂ)]
  · simp only [x,inv_inv,sub_sub_sub_cancel_right]
    linarith only [hb,norm_sub_le (r.y 2) (r.y 1),norm_sub_le (r.y 0) (r.a:ℂ)]
  · simp only [x,norm_inv]
    rw [norm_sub_rev (r.y 0),norm_sub_rev (r.y 1),norm_sub_rev (r.y 2)]
    exact sum_lower r hu
  · have h := r.mean_le_R.trans (r.small_mean_lt (by decide)).le
    rw [primitiveMean,Angle.reciprocal_first,norm_div,norm_mul,Complex.norm_ofNat,
      Complex.norm_natCast,Fin.sum_univ_three] at h
    norm_num [smallThreshold] at h
    have hx' (i : Fin 3) : x i = -reciprocal8 r.a r.y i := by
      unfold x reciprocal8
      rw [← inv_neg,neg_sub]
    rw [hx',hx',hx',← neg_add,← neg_add,norm_neg]
    linarith only [h]

end Borcea.Small.Quartic
