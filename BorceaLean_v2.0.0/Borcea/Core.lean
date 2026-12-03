import Mathlib

/-!
# Borcea's first variance conjecture: algebraic foundations

`m` is the number of non-target roots, and the polynomial degree is `m + 1`.
Root multiplicities are represented by a tuple indexed by `Fin m`.
This file contains explicit proof scripts, not axioms or `sorry` placeholders.
The scripts have not yet been compiled in Lean.
-/

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- The monic polynomial with distinguished root `a` and remaining roots `y`. -/
def targetPolynomial {m : ℕ} (a : ℂ) (y : Fin m → ℂ) : Polynomial ℂ :=
  (X - C a) * ∏ i : Fin m, (X - C (y i))

/-- Critical point of the labelled polynomial. -/
def Critical {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (w : ℂ) : Prop :=
  (targetPolynomial a y).derivative.eval w = 0

/-- Sum over non-target roots, with algebraic multiplicity. -/
def otherBudget {m : ℕ} (y : Fin m → ℂ) (c : ℂ) : ℝ :=
  ∑ i : Fin m, ‖y i - c‖

/-- Total sum of distances to `c`, including the distinguished root. -/
def totalBudget {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c : ℂ) : ℝ :=
  ‖a - c‖ + otherBudget y c

/-- Manuscript inequality (1.2), in division-free form. -/
def GershgorinAt {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c : ℂ) : Prop :=
  ∃ w : ℂ, Critical a y w ∧
    ‖((m : ℂ) + 1) * w - (m : ℂ) * a - c‖ ≤ otherBudget y c

/-- First-variance bound at a given centre, multiplied by the degree. -/
def BorceaAt {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c : ℂ) : Prop :=
  ∃ w : ℂ, Critical a y w ∧
    ((m : ℝ) + 1) * ‖w - a‖ ≤ totalBudget a y c

/-- Explicit geometric-median predicate. No uniqueness assumption. -/
def IsGeometricMedian {m : ℕ} (a : ℂ) (y : Fin m → ℂ) (c : ℂ) : Prop :=
  ∀ b : ℂ, totalBudget a y c ≤ totalBudget a y b

/-- Core algebraic identity behind the implication in Corollary 1.3. -/
theorem displacement_identity (m : ℕ) (a w c : ℂ) :
    ((m : ℂ) + 1) * (w - a) =
      (((m : ℂ) + 1) * w - (m : ℂ) * a - c) + (c - a) := by
  ring

/-- A scalar norm identity, including the cast of the degree. -/
theorem degree_norm (m : ℕ) (z : ℂ) :
    ‖((m : ℂ) + 1) * z‖ = ((m : ℝ) + 1) * ‖z‖ := by
  have hc : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by
    push_cast <;> rfl
  rw [hc, norm_mul, Complex.norm_natCast]
  push_cast <;> rfl

/-- Gershgorin strengthening implies the first-variance bound at every centre. -/
theorem gershgorinAt_implies_borceaAt {m : ℕ} {a : ℂ}
    {y : Fin m → ℂ} {c : ℂ} (hg : GershgorinAt a y c) : BorceaAt a y c := by
  obtain ⟨w, hw, hbound⟩ := hg
  refine ⟨w, hw, ?_⟩
  calc
    ((m : ℝ) + 1) * ‖w - a‖ = ‖((m : ℂ) + 1) * (w - a)‖ :=
      (degree_norm m (w - a)).symm
    _ = ‖(((m : ℂ) + 1) * w - (m : ℂ) * a - c) + (c - a)‖ := by
      rw [displacement_identity]
    _ ≤ ‖((m : ℂ) + 1) * w - (m : ℂ) * a - c‖ + ‖c - a‖ :=
      norm_add_le _ _
    _ ≤ otherBudget y c + ‖c - a‖ := add_le_add_right hbound _
    _ = totalBudget a y c := by
      rw [totalBudget, norm_sub_rev c a, add_comm]

/-- Division by the positive degree gives the usual pointwise mean bound. -/
theorem borceaAt_mean {m : ℕ} {a : ℂ} {y : Fin m → ℂ} {c : ℂ}
    (hb : BorceaAt a y c) :
    ∃ w : ℂ, Critical a y w ∧
      ‖w - a‖ ≤ totalBudget a y c / ((m : ℝ) + 1) := by
  obtain ⟨w, hw, hbound⟩ := hb
  refine ⟨w, hw, ?_⟩
  have hp : 0 < (m : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hp).2
  simpa only [mul_comm] using hbound

/-- The stronger claim in degree `m+1`, with all centres and labelled targets. -/
def GCdegree (m : ℕ) : Prop :=
  ∀ (a : ℂ) (y : Fin m → ℂ) (c : ℂ), GershgorinAt a y c

/-- The original claim in degree `m+1`, in the all-centres witness formulation. -/
def BorceaDegree (m : ℕ) : Prop :=
  ∀ (a : ℂ) (y : Fin m → ℂ) (c : ℂ), BorceaAt a y c

theorem gcDegree_implies_borceaDegree {m : ℕ} (h : GCdegree m) :
    BorceaDegree m := by
  intro a y c
  exact gershgorinAt_implies_borceaAt (h a y c)

/-- Degree two: the critical point is the midpoint of the two roots. -/
theorem quadratic_midpoint (a : ℂ) (y : Fin 1 → ℂ) :
    Critical a y ((a + y 0) / 2) := by
  unfold Critical targetPolynomial
  rw [Fin.prod_univ_one]
  simp [Polynomial.derivative_mul, Polynomial.derivative_sub] <;> ring

/-- Degree two satisfies even the stronger Gershgorin inequality. -/
theorem gcDegree_quadratic : GCdegree 1 := by
  intro a y c
  refine ⟨(a + y 0) / 2, quadratic_midpoint a y, ?_⟩
  have hid : ((1 : ℂ) + 1) * ((a + y 0) / 2) - (1 : ℂ) * a - c =
      y 0 - c := by ring
  simp only [Nat.cast_one]
  rw [hid]
  simp [otherBudget, Fin.sum_univ_one]

theorem borceaDegree_quadratic : BorceaDegree 1 :=
  gcDegree_implies_borceaDegree gcDegree_quadratic

/-- Elementary factorization in the reciprocal integral, manuscript §5.2. -/
theorem reciprocal_factor (h w x : ℂ) (hne : h - w ≠ 0) :
    (h - w) * (1 - x * (h - w)⁻¹) = h - x - w := by
  calc
    (h - w) * (1 - x * (h - w)⁻¹) =
        (h - w) - x * ((h - w) * (h - w)⁻¹) := by ring
    _ = h - x - w := by rw [mul_inv_cancel₀ hne]; ring

/-- The product identity underlying `F(x)` in the endpoint integral. -/
theorem reciprocal_product {m : ℕ} (h x : ℂ) (w : Fin m → ℂ)
    (hne : ∀ j, h - w j ≠ 0) :
    (∏ j : Fin m, (h - w j)) *
      (∏ j : Fin m, (1 - x * (h - w j)⁻¹)) =
    ∏ j : Fin m, (h - x - w j) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact reciprocal_factor h (w j) x (hne j)

end
end Borcea
