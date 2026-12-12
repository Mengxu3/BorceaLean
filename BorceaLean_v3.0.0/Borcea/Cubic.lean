import Borcea.Step4

/-!
# Cubics and the first variance

The two critical points of a cubic can be compared with two points
formed using rotations through plus and minus sixty degrees. The
parallelogram identity gives this comparison about an arbitrary centre.
In particular it proves the stronger Gershgorin assertion for cubics.
-/

open Polynomial

namespace Borcea

noncomputable section

private theorem cubic_parallelogram (v w : ℂ) :
    ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- If the two displaced products agree, a disk about zero containing
`z + u` and `z - u` contains at least one of `x` and `y`. -/
theorem cubic_pair_disk (x y z u : ℂ) (R : ℝ)
    (h : (x - z) * (y - z) = u ^ 2)
    (hp : ‖z + u‖ ≤ R) (hm : ‖z - u‖ ≤ R) :
    ‖x‖ ≤ R ∨ ‖y‖ ≤ R := by
  by_cases hu : u = 0
  · subst u
    simp only [add_zero] at hp
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    rcases mul_eq_zero.mp h with hx | hy
    · left
      rw [sub_eq_zero.mp hx]
      exact hp
    · right
      rw [sub_eq_zero.mp hy]
      exact hp
  have hplus : u * x + (x - z) * y = (u + (x - z)) * (z + u) := by
    linear_combination h
  have hminus : u * x - (x - z) * y = (u - (x - z)) * (z - u) := by
    linear_combination -h
  have scale (v w : ℂ) (hw : ‖w‖ ≤ R) :
      ‖v * w‖ ^ 2 ≤ ‖v‖ ^ 2 * R ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg _)
  have hsum : 2 * (‖u * x‖ ^ 2 + ‖(x - z) * y‖ ^ 2) ≤
      2 * (‖u‖ ^ 2 + ‖x - z‖ ^ 2) * R ^ 2 := by
    rw [← cubic_parallelogram, hplus, hminus, ← cubic_parallelogram,
      add_mul (‖u + (x - z)‖ ^ 2) (‖u - (x - z)‖ ^ 2)]
    exact add_le_add (scale _ _ hp) (scale _ _ hm)
  have hR : 0 ≤ R := (norm_nonneg _).trans hp
  have hsq (v : ℂ) (hv : R < ‖v‖) : R ^ 2 < ‖v‖ ^ 2 := by
    have ht : 0 < (‖v‖ - R) * (‖v‖ + R) := mul_pos (by linarith) (by linarith)
    linarith
  by_contra! hbad
  have hx := mul_lt_mul_of_pos_left (hsq x hbad.1)
    (pow_pos (norm_pos_iff.mpr hu) 2)
  have hy := mul_le_mul_of_nonneg_left (hsq y hbad.2).le (sq_nonneg ‖x - z‖)
  simp only [norm_mul, mul_pow] at hsum
  nlinarith only [hsum, hx, hy]

/-- A unit complex number whose complement also has modulus one. -/
private theorem cubic_rotation :
    ∃ t : ℂ, t ^ 2 - t + 1 = 0 ∧ ‖t‖ = 1 ∧ ‖1 - t‖ = 1 := by
  let t : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have tr : t.re = 1 / 2 := rfl
  have ti : t.im = Real.sqrt 3 / 2 := rfl
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 - t + 1 = 0 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im,
        Complex.one_re, Complex.one_im, tr, ti] <;>
      nlinarith only [hs]
  have hnorm : ‖t‖ = 1 := by
    have hs' : ‖t‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, tr, ti]
      nlinarith only [hs]
    nlinarith [norm_nonneg t]
  refine ⟨t, ht, hnorm, ?_⟩
  have he : 1 - t = -(t ^ 2) := by linear_combination ht
  rw [he, norm_neg, norm_pow, hnorm, one_pow]

/-- Evaluate the same derivative at the auxiliary point using its two
factorizations. The resulting product is independent of the target. -/
private theorem cubic_critical_identity (a : ℂ) (y w : Fin 2 → ℂ)
    (hf : CriticalFactorization a y w) (c t : ℂ) (ht : t ^ 2 - t + 1 = 0) :
    let z := (y 0 + y 1) / 2 - c
    let u := (t - 1 / 2) * (y 0 - y 1)
    (3 * w 0 - 2 * a - c - z) * (3 * w 1 - 2 * a - c - z) = u ^ 2 := by
  let q := (4 * a + y 0 + y 1) / 6
  dsimp only
  calc
    _ = 3 * ((targetPolynomial a y).derivative.eval q) := by
      unfold CriticalFactorization at hf
      rw [hf]
      simp [q, Fin.prod_univ_two]
      ring
    _ = -(3 / 4 : ℂ) * (y 0 - y 1) ^ 2 := by
      simp [q, targetPolynomial, Fin.prod_univ_two, Polynomial.derivative_mul,
        Polynomial.derivative_sub]
      ring
    _ = _ := by linear_combination -(y 0 - y 1) ^ 2 * ht

/-- The Gershgorin strengthening holds for every complex cubic,
including cubics with repeated roots. -/
theorem gcDegree_cubic : GCdegree 2 := by
  intro a y c
  obtain ⟨w, hf⟩ := exists_critical_factorization a y
  obtain ⟨t, ht, ht₁, ht₂⟩ := cubic_rotation
  let z := (y 0 + y 1) / 2 - c
  let u := (t - 1 / 2) * (y 0 - y 1)
  have hbound (b d : ℂ) : ‖t * (b - c) + (1 - t) * (d - c)‖ ≤
      ‖b - c‖ + ‖d - c‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, ht₁, ht₂, one_mul, le_refl]
  have hp : ‖z + u‖ ≤ otherBudget y c := by
    have he : z + u = t * (y 0 - c) + (1 - t) * (y 1 - c) := by
      dsimp [z, u]
      ring
    rw [he, otherBudget, Fin.sum_univ_two]
    exact hbound _ _
  have hm : ‖z - u‖ ≤ otherBudget y c := by
    have he : z - u = t * (y 1 - c) + (1 - t) * (y 0 - c) := by
      dsimp [z, u]
      ring
    rw [he, otherBudget, Fin.sum_univ_two, add_comm ‖y 0 - c‖]
    exact hbound _ _
  have hor := cubic_pair_disk (3 * w 0 - 2 * a - c) (3 * w 1 - 2 * a - c)
    z u (otherBudget y c) (cubic_critical_identity a y w hf c t ht) hp hm
  rcases hor with h | h
  · refine ⟨w 0, critical_of_factorization a y w hf 0, ?_⟩
    norm_num
    exact h
  · refine ⟨w 1, critical_of_factorization a y w hf 1, ?_⟩
    norm_num
    exact h

/-- Borcea's first variance bound in degree three. -/
theorem borceaDegree_cubic : BorceaDegree 2 :=
  gcDegree_implies_borceaDegree gcDegree_cubic

end
end Borcea
