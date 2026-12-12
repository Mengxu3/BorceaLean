import Borcea.BoxCheck
import Mathlib.Tactic.IntervalCases

/-!
# Numerical moment thresholds in all degrees m + 1 with m ≥ 6

The moment hypotheses are written with natural powers and squares.
In the first ten cases the upper limit L is exactly the one in the
paper. The infinite tail uses its uniform upper bound 19/100.
-/
namespace Borcea.BoxCheck
noncomputable section

def momentL (m : ℕ) : ℝ :=
  if m < 16 then 1 - (81/100)/(1 - 1/(2*(m : ℝ))) else 19/100

def momentZ (m : ℕ) : ℤ := if m < 10 then 760 else if m < 16 then 810 else 880

def momentK (m : ℕ) : ℝ :=
  if m < 10 then 93/100 else if m < 16 then 91/100 else 894/1000

/-- Split the second moment bound into a quadratic contribution at most
    c and a remainder at most H₂ - c. -/
private def Cert (m : ℕ) (D H₁ H₂ c : ℝ) : Prop :=
  1 + momentL m ≤ D ∧ 0 ≤ H₁ ∧ c ≤ H₂ ∧
  momentL m ^ m ≤ (93/100 * H₁)^2 ∧
  ((m : ℝ)+1)*momentL m ^ m ≤ (93/100 : ℝ)^2*c ∧
  (m : ℝ)^2 * ((m : ℝ)*momentL m / ((m : ℝ)-1))^(m-1) ≤
    (837/1000*(H₂-c))^2

private theorem cert_first {m : ℕ} (hm : 6 ≤ m) (hu : m < 10) :
    Cert m (115/100) (17/10000) (525/10000) (3/100000) := by
  interval_cases m <;> norm_num [Cert, momentL]

private theorem cert_second {m : ℕ} (hm : 10 ≤ m) (hu : m < 16) :
    Cert m (119/100) (1/10000) (4/1000) (1/1000000) := by
  interval_cases m <;> norm_num [Cert, momentL]

private theorem geom_one {m : ℕ} (hm : 16 ≤ m) :
    ((m : ℝ)+1)*(19/100 : ℝ)^m ≤ 17*(19/100 : ℝ)^16 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (m : ℝ) + 1 + 1 ≤ ((m : ℝ)+1) * 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have he : ((m : ℝ)+1+1)*(19/100) ≤ (m : ℝ)+1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith only [ih, mul_le_mul_of_nonneg_right he
      (show 0 ≤ (19/100 : ℝ)^m by positivity)]

private theorem geom_two {m : ℕ} (hm : 16 ≤ m) :
    (m : ℝ)^2*(21/100 : ℝ)^(m-1) ≤ 16^2*(21/100 : ℝ)^15 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have he : ((m : ℝ)+1)^2*(21/100) ≤ (m : ℝ)^2 := by
      have h : 16 ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    rw [Nat.cast_succ, show m+1-1 = m-1+1 by omega, pow_succ (21/100 : ℝ) (m-1)]
    linarith only [ih, mul_le_mul_of_nonneg_right he
      (show 0 ≤ (21/100 : ℝ)^(m-1) by positivity)]

private theorem cert_third {m : ℕ} (hm : 16 ≤ m) :
    Cert m (119/100) (1/100000) (2/10000) (1/10000000) := by
  have h : 16 ≤ (m : ℝ) := by exact_mod_cast hm
  have hu : (m : ℝ)*(19/100) / ((m : ℝ)-1) ≤ 21/100 := by
    rw [div_le_iff₀ (by linarith : 0 < (m : ℝ)-1)]
    linarith
  have hl : 0 ≤ (m : ℝ)*(19/100) / ((m : ℝ)-1) :=
    div_nonneg (by positivity) (by linarith)
  have h₁ := geom_one hm
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu (m-1))
    (sq_nonneg (m : ℝ))).trans (geom_two hm)
  simp only [Cert, momentL, if_neg (not_lt.mpr hm)]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · linarith only [h₁, mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (show 0 ≤ (19/100 : ℝ)^m by positivity)]
  · linarith only [h₁]
  · linarith only [h₂]

private theorem certificates {m : ℕ} (hm : 6 ≤ m) :
    ∃ A D H₁ H₂ c, Thresholds (momentZ m) A (momentK m) D H₁ H₂ ∧
      Cert m D H₁ H₂ c := by
  by_cases h : m < 10
  · simp only [momentZ, momentK, if_pos h]
    exact ⟨_, _, _, _, _, .first, cert_first hm h⟩
  by_cases k : m < 16
  · simp only [momentZ, momentK, if_neg h, if_pos k]
    exact ⟨_, _, _, _, _, .second, cert_second (not_lt.mp h) k⟩
  · simp only [momentZ, momentK, if_neg h, if_neg k]
    exact ⟨_, _, _, _, _, .third, cert_third (not_lt.mp k)⟩

/-- The two scalar estimates imply the row thresholds. Each hypothesis
    results from squaring the corresponding term of the formula for H*,
    using Bₘ ≥ 93/100. The second term is written before adding (m+1)u². -/
theorem moment_thresholds {m : ℕ} (hm : 6 ≤ m) {u v : ℝ}
    (hu : (93/100*u)^2 ≤ momentL m ^ m)
    (hv : (837/1000*v)^2 ≤
      (m : ℝ)^2 * ((m : ℝ)*momentL m / ((m : ℝ)-1))^(m-1)) :
    ∃ A D H₁ H₂, Thresholds (momentZ m) A (momentK m) D H₁ H₂ ∧
      1 + momentL m ≤ D ∧ u ≤ H₁ ∧ ((m : ℝ)+1)*u^2 + v ≤ H₂ := by
  obtain ⟨A, D, H₁, H₂, c, row, hd, h₁, h₂, h3, h4, h5⟩ := certificates hm
  refine ⟨A, D, H₁, H₂, row, hd, ?_, ?_⟩
  · have h := le_of_sq_le_sq (hu.trans h3) (by positivity)
    linarith only [h]
  · have r := le_of_sq_le_sq (hv.trans h5) (by linarith only [h₂])
    have p := (mul_le_mul_of_nonneg_left hu (show 0 ≤ (m : ℝ)+1 by positivity)).trans h4
    linarith only [r, p]

/-- Distance exclusion from the moment estimates, uniformly for m ≥ 6.
    Here t = p₀ e, u bounds the first reciprocal moment and v bounds
    the remainder of the second. -/
theorem exclude_center_all_degrees {m : ℕ} (hm : 6 ≤ m)
    {X : Fin (m+1) → ℂ} {l t : ℂ} {Z R u v : ℝ}
    (hR : 9/10 ≤ R) (ht : ‖t‖ = momentK m*R) (hX : ∀ i, ‖t‖ ≤ ‖X i-l‖)
    (hZ : (momentZ m : ℝ)/1000 ≤ Z) (hD : Z*‖t‖ ≤ 1 + momentL m)
    (hu : (93/100*u)^2 ≤ momentL m ^ m)
    (hv : (837/1000*v)^2 ≤
      (m : ℝ)^2 * ((m : ℝ)*momentL m / ((m : ℝ)-1))^(m-1))
    (h₁ : ‖∑ i, (X i-l)⁻¹‖ ≤ ((m : ℝ)+1)*u)
    (h₂ : ‖∑ i, ((X i-l)⁻¹)^2‖ ≤ ((m : ℝ)+1)*(((m : ℝ)+1)*u^2 + v)) :
    ((m : ℝ)+1)*R < ∑ i, ‖X i-(l+(Z : ℂ)*t)‖ := by
  obtain ⟨A, D, H₁, H₂, row, hd, he, hf⟩ := moment_thresholds hm hu hv
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [← Nat.cast_succ] at h₁' h₂' ⊢
  exact exclude_center row (Nat.succ_pos m) hR ht hX hZ (hD.trans hd) h₁' h₂'

end
end Borcea.BoxCheck
