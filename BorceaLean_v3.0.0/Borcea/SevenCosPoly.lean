import Borcea.SevenCosCode
import Borcea.CentralBox
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Trigonometric Taylor bounds on [0,3.14] -/
namespace Borcea.Seven
open Borcea.Central
noncomputable section

private def part (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 19, ((x:ℂ)*Complex.I)^k/k.factorial

private theorem part_error {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 314/100) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - part x‖ ≤ 500/10000000000 := by
  have h : ‖(x:ℂ)*Complex.I‖ = x := by rw [norm_mul,Complex.norm_I,mul_one,
    Complex.norm_of_nonneg hx]
  have ht : ‖(x:ℂ)*Complex.I‖ / ((19:ℕ).succ:ℝ) ≤ 1/2 := by
    rw [h]
    norm_num
    linarith
  refine (Complex.exp_bound' ht).trans ?_
  rw [h]
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hx hu _) (Nat.cast_nonneg _)) (by norm_num)) ?_
  norm_num [Nat.factorial]

private theorem re_term (x : ℝ) (k : ℕ) :
    (((x:ℂ)*Complex.I)^k/k.factorial).re =
      x^k*(Complex.I^(k%4)).re/k.factorial := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,mul_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Complex.I_pow_eq_pow_mod]

private theorem im_term (x : ℝ) (k : ℕ) :
    (((x:ℂ)*Complex.I)^k/k.factorial).im =
      x^k*(Complex.I^(k%4)).im/k.factorial := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,mul_pow,← Complex.ofReal_pow,
    Complex.im_ofReal_mul,Complex.I_pow_eq_pow_mod]

set_option maxHeartbeats 800000 in
private theorem re_formula (x : ℕ) :
    (part (val x)).re = ((cPos x:ℝ)-cNeg x)/trigDen/10000000000-1 := by
  rw [part, Complex.re_sum]
  simp_rw [re_term]
  norm_num [Finset.sum_range_succ, Nat.factorial, Complex.I_sq, Complex.I_pow_three,
    cPos, cNeg, trigDen, S, val]
  ring

set_option maxHeartbeats 800000 in
private theorem im_formula (x : ℕ) :
    (part (val x)).im = ((sPos x:ℝ)-sNeg x)/trigDen/10000000000-1 := by
  rw [part, Complex.im_sum]
  simp_rw [im_term]
  norm_num [Finset.sum_range_succ, Nat.factorial, Complex.I_sq, Complex.I_pow_three,
    sPos, sNeg, trigDen, S, val]
  ring

theorem cos_error {x : ℕ} (hx : x ≤ 31400000000) :
    |Real.cos (val x)-(((cPos x:ℝ)-cNeg x)/trigDen/10000000000-1)| ≤ 500/10000000000 := by
  have hu : val x ≤ 314/100 := by
    unfold val; linarith only [show (x:ℝ) ≤ 31400000000 by exact_mod_cast hx]
  have he := (Complex.abs_re_le_norm _).trans (part_error (by unfold val; positivity) hu)
  rwa [Complex.sub_re,Complex.exp_ofReal_mul_I_re,re_formula] at he

theorem sin_error {x : ℕ} (hx : x ≤ 31400000000) :
    |Real.sin (val x)-(((sPos x:ℝ)-sNeg x)/trigDen/10000000000-1)| ≤ 500/10000000000 := by
  have hu : val x ≤ 314/100 := by
    unfold val; linarith only [show (x:ℝ) ≤ 31400000000 by exact_mod_cast hx]
  have he := (Complex.abs_im_le_norm _).trans (part_error (by unfold val; positivity) hu)
  rwa [Complex.sub_im,Complex.exp_ofReal_mul_I_im,im_formula] at he

end
end Borcea.Seven
