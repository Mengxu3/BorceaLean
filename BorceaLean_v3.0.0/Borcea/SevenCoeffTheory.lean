import Borcea.SevenRegion

/-!
# The three initial coefficients in terms of the reciprocal mean

The error after replacing the second coefficient by its value on a
constant tuple equals half the sum of the squared centered reciprocals,
up to sign. Its norm is controlled by their total squared norm.
-/

open Polynomial Finset Real
open scoped ComplexConjugate
namespace Borcea.Seven.Region
open Central
noncomputable section
variable {m : ℕ}

private theorem first_three (q : Fin m → ℂ) (s : Finset (Fin m)) :
    let f := ∏ i ∈ s, (1+Polynomial.X*C (-q i))
    f.coeff 0 = 1 ∧ f.coeff 1 = -(∑ i ∈ s, q i) ∧
    2*f.coeff 2 = (∑ i ∈ s, q i)^2 - ∑ i ∈ s, (q i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,add_mul,one_mul,
      mul_assoc,Polynomial.coeff_add,coeff_X_mul_zero,coeff_X_mul,coeff_C_mul,
      h0,h1,add_zero,mul_one]
    exact ⟨trivial,by ring,by linear_combination h2⟩

private theorem centered_sq (q : Fin m → ℂ) (μ : ℂ) (he : ∑ i, q i = m*μ)
    (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖∑ i, (q i - μ)^2‖ ≤ (m:ℝ)*(1-‖μ‖^2) := by
  have h (i : Fin m) : ‖(q i-μ)^2‖ ≤ 1 - 2*(q i * conj μ).re + ‖μ‖^2 := by
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hq i) 2
    rw [Complex.sq_norm,Complex.normSq_apply] at hu
    linarith only [hu]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Complex.re_sum,
    ← Finset.sum_mul,he,mul_assoc,Complex.mul_conj,Complex.mul_re]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
  linarith

private theorem coefficient_delta (q : Fin m → ℂ) (μ : ℂ) (he : ∑ i, q i = m*μ)
    (hq : ∀ i, ‖q i‖ ≤ 1) :
    let f := ∏ i, (1+Polynomial.X*C (-q i))
    ‖2*f.coeff 2 - (m:ℂ)*(m-1)*μ^2‖ ≤ (m:ℝ)*(1-‖μ‖^2) := by
  intro f
  have hh : 2*f.coeff 2 - (m:ℂ)*(m-1)*μ^2 = -(∑ i, (q i-μ)^2) := by
    unfold f
    rw [(first_three q univ).2.2]
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hh,norm_neg]
  exact centered_sq q μ he hq

variable (d : Region) (r : Residual m)

private theorem mean_sum : ∑ i, reciprocal8 r.a r.w i = (m:ℂ)*primitiveMean r.a r.w := by
  rw [primitiveMean,mul_div_cancel₀ _ (by exact_mod_cast r.positive_degree.ne')]

theorem coeff_zero : d.coeff r 0 = cos (val d.β) := by
  rw [coeff,(first_three _ univ).1,mul_one,Complex.exp_ofReal_mul_I_re,angle]
  split <;> simp

theorem coeff_one :
    d.coeff r 1 = (m:ℝ)*(|(primitiveMean r.a r.w).im| * sin (val d.β)
      - (primitiveMean r.a r.w).re * cos (val d.β)) := by
  rw [coeff,(first_three _ univ).2.1,mean_sum,mul_neg,← mul_assoc,mul_comm _ (m:ℂ),
    mul_assoc,Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,angle]
  split
  · rw [abs_of_nonneg ‹_›]
    ring
  · rw [abs_of_neg (lt_of_not_ge ‹_›),cos_neg,sin_neg]
    ring

theorem coeff_two :
    let x := (primitiveMean r.a r.w).re
    let y := |(primitiveMean r.a r.w).im|
    |2*d.coeff r 2-(m:ℝ)*(m-1)*((x^2-y^2)*cos (val d.β)-2*x*y*sin (val d.β))| ≤
      (m:ℝ)*(1-x^2-y^2) := by
  intro x y
  let μ := primitiveMean r.a r.w
  let F := (∏ i, (1+Polynomial.X*C (-reciprocal8 r.a r.w i)))
  let u := Complex.exp ((d.angle r:ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := by simp [u]
  have h₁ : (u*μ^2).re = (x^2-y^2)*cos (val d.β)-2*x*y*sin (val d.β) := by
    unfold u μ x y
    rw [pow_two (primitiveMean _ _),Complex.mul_re,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,angle]
    split
    · rw [abs_of_nonneg ‹_›]
      ring
    · rw [abs_of_neg (lt_of_not_ge ‹_›),cos_neg,sin_neg]
      ring
  have he : u*(2*F.coeff 2 - (m:ℂ)*(m-1)*μ^2) =
      2*(u*F.coeff 2)-(((m:ℝ)*(m-1):ℝ):ℂ)*(u*μ^2) := by push_cast; ring
  have h := Complex.abs_re_le_norm (u*(2*F.coeff 2 - (m:ℂ)*(m-1)*μ^2))
  rw [norm_mul,hu,one_mul] at h
  have hs := h.trans (coefficient_delta _ _ (mean_sum r) (primitive_reciprocal_le r.closed))
  rw [he,Complex.sub_re,Complex.re_ofReal_mul,h₁,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,
    Complex.sq_norm,Complex.normSq_apply] at hs
  convert hs using 1
  unfold x y μ
  rw [sq_abs]
  ring

theorem coeff_min (hm : m ≤ 30) {k : ℕ} (hk : k ≤ 2) : -1000 ≤ d.coeff r k := by
  let μ := primitiveMean r.a r.w
  have hμ : ‖μ‖ ≤ 1 := by
    have he := norm_sum_le univ (reciprocal8 r.a r.w)
    rw [mean_sum,norm_mul,Complex.norm_natCast] at he
    have h := he.trans (sum_le_sum (fun i _ => primitive_reciprocal_le r.closed i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast r.positive_degree : 0 < (m:ℝ))
  have hp : (m:ℝ) ≤ 30 := by exact_mod_cast hm
  have hu : ‖Complex.exp ((d.angle r:ℂ)*Complex.I)‖ = 1 := by simp
  unfold coeff
  apply (neg_le_neg_iff.mpr ?_).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [norm_mul,hu,one_mul]
  interval_cases k
  · rw [(first_three _ univ).1,norm_one];norm_num
  · rw [(first_three _ univ).2.1,mean_sum,norm_neg,norm_mul,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hμ).trans (by linarith)
  · let f := ∏ i, (1+Polynomial.X*C (-reciprocal8 r.a r.w i))
    have h := coefficient_delta _ _ (mean_sum r) (primitive_reciprocal_le r.closed)
    have hn := (norm_sub_norm_le (2*f.coeff 2) ((m:ℂ)*(m-1)*μ^2)).trans h
    rw [norm_mul,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_natCast,norm_pow] at hn
    have hm₁ : 0 ≤ (m:ℝ)-1 := by
      have hm₂ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from r.positive_degree)
      linarith
    rw [← show (((m:ℝ)-1:ℝ):ℂ) = (m:ℂ)-1 by push_cast; rfl,
      Complex.norm_of_nonneg hm₁] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hμ 2
    change ‖f.coeff 2‖ ≤ 1000
    change 2*‖f.coeff 2‖-(m:ℝ)*(m-1)*‖μ‖^2 ≤ (m:ℝ)*(1-‖μ‖^2) at hn
    linarith only [hn,mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg m) hm₁),
      mul_nonneg (Nat.cast_nonneg m) (sq_nonneg ‖μ‖),pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2]

end
end Borcea.Seven.Region
