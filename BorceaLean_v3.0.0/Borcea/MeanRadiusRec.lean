import Borcea.MeanRadius

/-!
# One-dimensional integrals for the offset polynomial

The recurrence follows by integrating the derivative of
`v * (l + a*v²)^((m+2)/2)`. All integrals in this module are real.
-/
open Set MeasureTheory Real
namespace Borcea
noncomputable section

theorem meanI_eq (m : ℕ) (l x : ℝ) :
    meanI m l x = x * meanH m l (x^2/(1-l)) := by
  by_cases hx : x = 0
  · simp [hx, meanI]
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun v : ℝ => (l + v^2/(1-l))^((m:ℝ)/2)) hx
  simp only [mul_zero, mul_one, smul_eq_mul, mul_pow, mul_div_right_comm (x^2)] at he
  unfold meanH meanI
  rw [he]
  field_simp

theorem mean_cont (m : ℕ) (l a : ℝ) :
    Continuous (fun v : ℝ => (l+a*v^2)^((m:ℝ)/2)) :=
  (by fun_prop : Continuous (fun v : ℝ => l+a*v^2)).rpow_const (fun _ => .inr (by positivity))

@[simp] theorem meanH_zero (l a : ℝ) : meanH 0 l a = 1 := by
  simp [meanH]

private theorem mc (m : ℕ) (l a t : ℝ) :
    Continuous (fun v : ℝ => t*(l+a*v^2)^((m:ℝ)/2)) := continuous_const.mul (mean_cont m l a)

theorem meanH_rec (m : ℕ) {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    meanH (m+2) l a = (l+a)^(((m:ℝ)+2)/2) +
      (((m:ℝ)+2)/((m:ℝ)+1))*l*meanH m l a := by
  let F (n : ℕ) (x : ℝ) := (l+a*x^2)^((n:ℝ)/2)
  have hf (x : ℝ) : HasDerivAt (fun v => v*F (m+2) v)
      ((((m:ℝ)+2)+1)*F (m+2) x - (((m:ℝ)+2)*l)*F m x) x := by
    have hd := (((hasDerivAt_id' x).pow 2).const_mul a).const_add l
    have hq : 1 ≤ (↑(m+2:ℕ):ℝ)/2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := (hasDerivAt_id' x).mul (hd.rpow_const (.inr hq))
    dsimp [F]
    convert h using 1
    simp only [Pi.pow_apply]
    push_cast
    rw [show ((m:ℝ)+2)/2 - 1 = (m:ℝ)/2 by ring,
      show ((m:ℝ)+2)/2 = (m:ℝ)/2 + 1 by ring,
      Real.rpow_add_of_nonneg (by positivity) (by positivity) zero_le_one, Real.rpow_one]
    ring
  have h₁ := (mc (m+2) l a ((((m:ℝ)+2)+1))).intervalIntegrable (μ := volume) 0 1
  have h₂ := (mc m l a (((m:ℝ)+2)*l)).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hf v) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold meanH
  dsimp [F] at h
  simp only [zero_mul, sub_zero, one_pow, mul_one, one_mul, Nat.cast_add, Nat.cast_ofNat] at h ⊢
  rw [← h]
  field_simp
  ring

theorem meanH_mono {l a L A : ℝ} (m : ℕ)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hl' : l ≤ L) (ha' : a ≤ A) :
    meanH m l a ≤ meanH m L A := by
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    ((mean_cont m l a).intervalIntegrable _ _) ((mean_cont m L A).intervalIntegrable _ _) ?_)
    (by positivity)
  intro v _
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add hl' (mul_le_mul_of_nonneg_right ha' (sq_nonneg _))) (by positivity)

theorem meanH_convex {l a L A p q : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hl' : 0 ≤ L) (ha' : 0 ≤ A)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : p+q=1) :
    meanH m (p*l+q*L) (p*a+q*A) ≤ p*meanH m l a + q*meanH m L A := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hc := convexOn_rpow (show 1 ≤ (m:ℝ)/2 by linarith)
  have h₁ := (mc m l a p).intervalIntegrable (μ := volume) 0 1
  have h₂ := (mc m L A q).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((mean_cont m (p*l+q*L) (p*a+q*A)).intervalIntegrable _ _) (h₁.add h₂)
    (fun x _ => by
      rw [show p*l+q*L+(p*a+q*A)*x^2=p*(l+a*x^2)+q*(L+A*x^2) by ring]
      exact hc.2 (show l+a*x^2 ∈ Ici (0:ℝ) from by exact (by positivity : 0 ≤ l+a*x^2))
        (show L+A*x^2 ∈ Ici (0:ℝ) from by exact (by positivity : 0 ≤ L+A*x^2)) hp hq ht)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold meanH
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ)+1 by positivity)]

theorem meanH_at_zero (m : ℕ) : meanH m 0 1 = 1 := by
  unfold meanH
  have he : (∫ v in (0:ℝ)..1, (0+1*v^2)^((m:ℝ)/2)) = ∫ v in (0:ℝ)..1, v^m := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    dsimp only
    rw [zero_add, one_mul, ← Real.rpow_natCast_mul hv.1]
    norm_num
    rw [show (2:ℝ) * ((m:ℝ) / 2) = m by ring, Real.rpow_natCast]
  rw [he, integral_pow]
  simp
  field_simp

theorem meanH_odd (m : ℕ) {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) {s : ℝ} (hs : 0 < s) :
    meanH (m+1) l a ≤ ((m:ℝ)+2)/(2*s) *
      (s^2 * meanH m l a / ((m:ℝ)+1) + meanH (m+2) l a / ((m:ℝ)+3)) := by
  have h₁ := (mc m l a (s^2)).intervalIntegrable (μ := volume) 0 1
  have h₂ := (mean_cont (m+2) l a).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((mc (m+1) l a (2*s)).intervalIntegrable _ _) (h₁.add h₂)
    (fun x _ => by
      have hx : 0 ≤ l+a*x^2 := by positivity
      push_cast
      rw [show ((m:ℝ)+1)/2 = (m:ℝ)/2+1/2 by ring, show ((m:ℝ)+2)/2 = (m:ℝ)/2+1 by ring,
        Real.rpow_add_of_nonneg hx (by positivity) (by positivity),
        Real.rpow_add_of_nonneg hx (by positivity) zero_le_one,
        ← Real.sqrt_eq_rpow, Real.rpow_one]
      have hh := sq_nonneg (s - √(l+a*x^2))
      rw [sub_sq, Real.sq_sqrt hx] at hh
      linarith only [mul_nonneg hh (Real.rpow_nonneg hx ((m:ℝ)/2))])
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold meanH
  push_cast at h ⊢
  rw [show (m:ℝ)+1+1=m+2 by ring, show (m:ℝ)+2+1=m+3 by ring, mul_div_assoc (s^2),
    mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1 ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+3 ≠ 0)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ)+2 by positivity)]

theorem meanI_le_h (m : ℕ) {l L h k R : ℝ} (hl : 0 ≤ l) (hu : l ≤ L)
    (hh : 0 < h) (hk : 0 ≤ k) (hr : 0 < R) (he : l = 1-R^2/h) :
    meanI m l (k*R) ≤ R*k*meanH m L (k^2*h) := by
  have hd : 1-l=R^2/h := by linarith
  rw [meanI_eq, hd, show (k*R)^2 / (R^2/h) = k^2*h by field_simp, mul_comm k R]
  exact mul_le_mul_of_nonneg_left (meanH_mono m hl (by positivity) hu le_rfl) (by positivity)

end
end Borcea
