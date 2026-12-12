import Borcea.SevenLog
import Borcea.SevenRegion

/-! # Projection of the elementary logarithmic disk

The sign of the angle follows the sign of the imaginary part of the
mean. This allows the same bounds on both reflected halves of a box.
-/
namespace Borcea.Seven
open Central

theorem phase_abs {u v l h β R t : ℝ} (hl : l ≤ t*|u|) (hh : t*|u| ≤ h)
    (he : |v+t*u| ≤ R) :
    |(if 0 ≤ u then β else -β) + v| ≤ max (β-l) (h-β) + R := by
  have hβ : |β-t*(|u|)| ≤ max (β-l) (h-β) := by
    exact abs_le.mpr ⟨by linarith only [hh,le_max_right (β-l) (h-β)],
      by linarith only [hl,le_max_left (β-l) (h-β)]⟩
  split
  next hu =>
    rw [abs_of_nonneg hu] at hβ
    rw [show β + v = β-t*u + (v+t*u) by ring]
    exact (abs_add_le _ _).trans (add_le_add hβ he)
  next hu =>
    rw [abs_of_neg (lt_of_not_ge hu),mul_neg] at hβ
    rw [show -β + v = -(β- -(t*u)) + (v+t*u) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) he)

theorem projection {m : ℕ} {r : Residual m} {d : Region} (hd : d.Fits r) {j : ℕ}
    (hj : j ≤ 90) (hj5 : j%5 = 0) :
    ∃ w : ℂ, d.proj r ((j:ℝ)/100) = Real.cos w.im * Real.exp w.re ∧
    Real.exp w.re = ‖endpointF9 r.a r.w ((j:ℝ)/100)‖ ∧
    |w.im| ≤ max (val d.β-m*val d.i*val (arcLo j)) (m*val d.j*val (arcHi j)-val d.β) +
      m*val (radHi j) ∧
    -(m*val d.r*val (arcHi j)+m*val (radHi j)) ≤ w.re ∧
    w.re ≤ m*val (radHi j) - m*val d.l*val (arcLo j) := by
  obtain ⟨a,hl,hh,h⟩ := log_disk r hj hj5
  let x := (j:ℝ)/100
  let z := primitiveLog r.a r.w x
  let μ := primitiveMean r.a r.w
  have hx : x < 1 := by unfold x; linarith only [show (j:ℝ) ≤ 90 by exact_mod_cast hj]
  have he : Complex.exp z = endpointF9 r.a r.w x :=
    primitiveLog_exp r.closed (by unfold x; positivity) hx
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,zero_add,sub_zero,add_zero]
    at hr hi
  have hv (k : ℕ) : 0 ≤ val k := by unfold val; positivity
  have ha := (hv _).trans hl
  have hl' : m * val d.l * val (arcLo j) ≤ m * μ.re * a :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd.l (Nat.cast_nonneg m)) hl (hv _)
      (mul_nonneg (Nat.cast_nonneg _) ((hv _).trans hd.l))
  have hh' : m * μ.re * a ≤ m * val d.r * val (arcHi j) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd.re (Nat.cast_nonneg m)) hh ha
      (mul_nonneg (Nat.cast_nonneg _) (hv _))
  refine ⟨(d.angle r:ℂ)*Complex.I + z,?_,?_,?_,?_,?_⟩
  · rw [Region.proj,← he,← Complex.exp_add,Complex.exp_re,mul_comm]
  · rw [← he,Complex.norm_exp,Complex.add_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,zero_add]
  · rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Region.angle]
    apply phase_abs (t := (m:ℝ)*a)
    · rw [mul_right_comm (m:ℝ) a]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd.i (Nat.cast_nonneg m)) hl
        (hv _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    · rw [mul_right_comm (m:ℝ) a]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd.j (Nat.cast_nonneg m)) hh ha
        (mul_nonneg (Nat.cast_nonneg _) (hv _))
    · rw [mul_right_comm (m:ℝ) a]
      exact hi
  · rw [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_add]
    change |z.re + (m:ℝ)*μ.re*a| ≤ _ at hr
    linarith only [(abs_le.mp hr).1,hh']
  · rw [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_add]
    change |z.re + (m:ℝ)*μ.re*a| ≤ _ at hr
    linarith only [(abs_le.mp hr).2,hl']

end Borcea.Seven
