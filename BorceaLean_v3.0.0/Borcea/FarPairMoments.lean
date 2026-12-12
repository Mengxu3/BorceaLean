import Borcea.FarPairChord
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Integrating the two chord endpoints

The beta integral converts the t-moments into inverse binomial
coefficients. The θ-moments give the rational factors c and e of
the error calculation in Section 4.
-/
namespace Borcea.Far
open Finset MeasureTheory
noncomputable section

theorem beta_factor (m j : ℕ) (hj : j ≤ m) :
    ((m:ℝ)+1)*(∫ t in (0:ℝ)..1, t^j*(1-t)^(m-j)) = ((m.choose j:ℝ))⁻¹ := by
  let a := m-j
  have hs : j+(a+1) = m+1 := by omega
  have hb := Complex.betaIntegral_eval_nat_add_one_right (u := (j:ℂ)+1)
      (by simp; positivity) a
  simp only [Complex.betaIntegral,add_sub_cancel_right,Complex.cpow_natCast] at hb
  have hp : ∏ i ∈ range (a+1), ((j:ℂ)+1+i) = ((j+1).ascFactorial (a+1):ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have hd : ((j+1).ascFactorial (a+1):ℂ) =
      ((m:ℂ)+1) * (m.choose j : ℂ) * a.factorial := by
    have hk : j.factorial * (j+1).ascFactorial (a+1) =
        j.factorial * ((m+1) * m.choose j * a.factorial) := by
      rw [Nat.factorial_mul_ascFactorial, hs, Nat.factorial_succ,
        ← Nat.choose_mul_factorial_mul_factorial hj]
      dsimp [a]
      ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) hk
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  rw [hb, hp, hd]
  have hk : (m.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have ha : (a.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

def cMoment (h r : ℕ) :=
  let b := ((h:ℝ)-2)/h
  ∑ l ∈ range (r+1), (r.choose l:ℝ)*b^(r-l)*(1-b)^l*(2/(l+2:ℝ))

def eMoment (h r : ℕ) :=
  let b := ((h:ℝ)-2)/h
  2*b^r/(((r:ℝ)+1)*((r:ℝ)+2))

private theorem moment1 (h r : ℕ) :
    (∫ θ in (0:ℝ)..1, 2*θ * (((h:ℝ)-2)/h*(1-θ)+θ*1)^r) = cMoment h r := by
  let b := ((h:ℝ)-2)/h
  let g (l : ℕ) (θ : ℝ) := ((r.choose l:ℝ)*b^(r-l)*(1-b)^l)*(2*θ^(l+1))
  have he (θ : ℝ) : 2*θ * (b*(1-θ)+θ*1)^r = ∑ l ∈ range (r+1), g l θ := by
    rw [show b*(1-θ)+θ*1 = θ*(1-b)+b by ring,add_pow,Finset.mul_sum]
    exact sum_congr rfl (fun l _ => by unfold g; rw [mul_pow,pow_succ]; ring)
  change (∫ θ in (0:ℝ)..1, 2*θ * (b*(1-θ)+θ*1)^r) = _
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f := g)
    (fun i _ => Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)]
  unfold cMoment
  apply sum_congr rfl
  intro l _
  unfold g b
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow, zero_pow (show l+1+1 ≠ 0 by omega), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

private theorem moment0 (h r : ℕ) :
    (∫ θ in (0:ℝ)..1, 2*θ * (((h:ℝ)-2)/h*(1-θ)+θ*0)^r) = eMoment h r := by
  have he := beta_factor (r+1) 1 (by omega)
  simp only [Nat.add_sub_cancel,pow_one,Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at he
  let b := ((h:ℝ)-2)/h
  have hp (θ : ℝ) : 2*θ * (b*(1-θ)+θ*0)^r = 2*b^r*(θ*(1-θ)^r) := by
    rw [mul_zero,add_zero,mul_pow]; ring
  change (∫ θ in (0:ℝ)..1, 2*θ * (b*(1-θ)+θ*0)^r) = 2*b^r/(((r:ℝ)+1)*((r:ℝ)+2))
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul,
    show (r:ℝ)+2 = (r:ℝ)+1+1 by ring, div_mul_eq_div_div, div_eq_mul_inv _ ((r:ℝ)+1),
    ← he]
  field_simp


def chordWeight (h : ℕ) (ω q : ℝ) (r : ℕ) :=
  ((h-2).choose r:ℝ)*(ω/((h:ℝ)-2))^r*mix q (cMoment h r) (eMoment h r)

def chordSum (h : ℕ) (ω q t : ℝ) :=
  ∑ r ∈ range (h-2+1), chordWeight h ω q r * (t^r*(1-t)^(h-2-r))

def chordTerm (h r : ℕ) (q θ : ℝ) :=
  let b := ((h:ℝ)-2)/h
  2*θ * mix q ((b*(1-θ)+θ*1)^r) ((b*(1-θ)+θ*0)^r)

private theorem chordTerm_integral (h r : ℕ) (q : ℝ) :
    (∫ θ in (0:ℝ)..1, chordTerm h r q θ) = mix q (cMoment h r) (eMoment h r) := by
  let g (d θ : ℝ) := 2*θ * (((h:ℝ)-2)/h*(1-θ)+θ*d)^r
  have he (θ : ℝ) : chordTerm h r q θ = (1-q)*g 1 θ + q*g 0 θ := by
    unfold chordTerm mix g
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold g
  rw [moment1,moment0]
  rfl

theorem profile_integral (h : ℕ) (ω q t : ℝ) :
    (∫ θ in (0:ℝ)..1, 2*θ * mix q (profile h ω t θ 1) (profile h ω t θ 0)) =
      chordSum h ω q t := by
  let F (r : ℕ) (θ : ℝ) := (((h-2).choose r:ℝ)*(ω/((h:ℝ)-2))^r * (t^r*(1-t)^(h-2-r))) *
    chordTerm h r q θ
  have he (θ : ℝ) : 2*θ * mix q (profile h ω t θ 1) (profile h ω t θ 0) =
      ∑ r ∈ range (h-2+1), F r θ := by
    unfold profile mix
    rw [add_comm (1-t),add_comm (1-t),add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
      ← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold F chordTerm mix
    simp only [mul_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f := F)
    (fun r _ => Continuous.intervalIntegrable (by unfold F chordTerm mix; fun_prop) _ _)]
  unfold chordSum
  refine sum_congr rfl fun r _ => ?_
  unfold F chordWeight
  rw [intervalIntegral.integral_const_mul,chordTerm_integral]
  ring

def errorFactor (m k h : ℕ) (W ω q : ℝ) :=
  ∑ i ∈ range (k+1), ∑ r ∈ range (h-2+1),
    ((k.choose i:ℝ)*W^i)*chordWeight h ω q r / (m.choose (2+i+r):ℝ)

set_option maxHeartbeats 600000 in
theorem integrated_error_factor {m k h : ℕ} (hm : k+h=m) (hh : 3 ≤ h) (W ω q : ℝ) :
    ((m:ℝ)+1) * (∫ t in (0:ℝ)..1, (1-t+t*W)^k * t^2 * chordSum h ω q t) =
      errorFactor m k h W ω q := by
  let G (i r : ℕ) (t : ℝ) := ((k.choose i:ℝ)*W^i)*chordWeight h ω q r *
    (t^(2+i+r)*(1-t)^(k-i+(h-2-r)))
  have he (t : ℝ) : (1-t+t*W)^k * t^2 * chordSum h ω q t =
      ∑ i ∈ range (k+1), ∑ r ∈ range (h-2+1), G i r t := by
    rw [add_comm (1-t), add_pow, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [chordSum, Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold G
    rw [mul_pow,pow_add,pow_add,pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f := fun i t => ∑ r ∈ range (h-2+1), G i r t)
    (fun i _ => Continuous.intervalIntegrable (by unfold G; fun_prop) _ _), Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finset_sum (f := G i)
    (fun r _ => Continuous.intervalIntegrable (by unfold G; fun_prop) _ _), Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hi' := mem_range.mp hi
  have hr' := mem_range.mp hr
  unfold G
  rw [intervalIntegral.integral_const_mul,mul_left_comm,
    show k-i+(h-2-r) = m-(2+i+r) by omega, beta_factor _ _ (by omega), div_eq_mul_inv]

end
end Borcea.Far
