import Borcea.ExRadGeometry
import Borcea.ExRadInterior
import Borcea.Remaining

/-! The modulus from one to the endpoint in the outer integral. -/
namespace Borcea.Exterior
open Real Finset
noncomputable section

theorem extrad {m : ℕ} (r : Residual m) (ha : 2 ≤ r.a) {y : ℝ} (hy : 1 ≤ y)
    (hy' : y ≤ r.a - (if r.a ≤ 3 then 3/10 else 0)) :
    ‖endpointF9 r.a r.w y‖ ≤ Real.exp (-((m:ℝ)/r.a)*
      ((if 1/r.a ≤ 3/10 then 55/100 - 26/100/y else 1/4)*y)) := by
  let a := r.a
  let p := y/a
  let s := decide (1/a ≤ 3/10)
  let w := Boundary.slope s y
  let v := 1+p/2-w
  let G (R : ℝ) := p*(v*R-(1+p/2))
  have ha₀ : 0 < a := r.pos
  have hya : y ≤ a := by unfold a; split at hy' <;> linarith
  have hp : 0 ≤ p := div_nonneg (by linarith) ha₀.le
  have hp' : p ≤ 1 := (div_le_one ha₀).mpr hya
  have hw : w ≤ 55/100 := Boundary.slope_le s hy
  have hv : 0 ≤ v := by unfold v; linarith
  have hva : 1+p ≤ a*v := by
    by_cases hu : 1/a ≤ 3/10
    · have he := (div_le_iff₀ ha₀).mp hu
      have hh : 3 ≤ a := by linarith
      linarith only [show 9/20+p/2 ≤ v by unfold v; linarith,
        mul_le_mul_of_nonneg_right hh hv, hp]
    · have hw' : w = 1/4 := by unfold w Boundary.slope s; rw [decide_eq_false hu]; rfl
      have he : 2 ≤ a := ha
      linarith only [mul_le_mul_of_nonneg_right he hv,show v = 3/4+p/2 by unfold v; rw [hw']; ring]
  have hG : Monotone G := by
    intro x z h
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left h hv) le_rfl) hp
  have circ (j : ℝ) (hj : -1 ≤ j) (hj' : j ≤ 1) :
      Boundary.poly y p j ≤ Real.exp (2*G (a+j)) := by
    have he : G (a+j) = Boundary.lin s y p j := by
      change p*(v*(a+j)-(1+p/2)) = (y+p*j)*v-p*(1+p/2)
      have he₀ : p*a = y := div_mul_cancel₀ y ha₀.ne'
      linear_combination v * he₀
    rw [he]
    exact Boundary.bound ha hy hy' hj hj'
  have hend : y-1 ≤ Real.exp (G (a-1)) := by
    have hc := circ (-1) le_rfl (by norm_num)
    rw [← sub_eq_add_neg,two_mul, Real.exp_add, ← sq] at hc
    exact le_of_sq_le_sq ((show (y-1)^2 = Boundary.poly y p (-1) by unfold Boundary.poly; ring).trans_le hc)
      (exp_pos _).le
  have bound (j : Fin m) : ‖1-(y:ℂ)*reciprocal8 r.a r.w j‖ ≤ Real.exp (G ‖r.w j‖) :=
    geo ha hy hya (r.closed j) G hG (left_bound ha₀ (by linarith) rfl hva)
      (right_bound ha hya hp hp' hv hend) circ
  rw [endpointF9, norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => bound j)).trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp]
  have hw' : (if 1/r.a ≤ 3/10 then 55/100-26/100/y else 1/4) = w := by
    simp [w,Boundary.slope,s,a]
  rw [hw']
  calc
    _ = p*(v*(∑ j, ‖r.w j‖)-m*(1+p/2)) := by
      unfold G
      rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ p*(v*m-m*(1+p/2)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left r.sum_norm hv) le_rfl) hp
    _ = _ := by unfold v p a; ring

end
end Borcea.Exterior
