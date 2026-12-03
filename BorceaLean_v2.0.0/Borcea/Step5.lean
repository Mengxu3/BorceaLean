
import Borcea.Step4

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- AM-GM in natural-power form. -/
theorem amgm_fin_pow {m : ℕ}
    (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ((∑ i, x i) / (m : ℝ)) ^ m := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : (∑ _i : Fin m, (1 : ℝ)) = (m : ℝ) := by
    simp
  have hgm :=
    Real.geom_mean_le_arith_mean
      (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) x
      (by intros; positivity)
      (by rw [hs]; exact hmR)
      (fun i _ => hx i)
  simp only [Real.rpow_one, one_mul, hs] at hgm
  have hp : 0 ≤ ∏ i, x i :=
    Finset.prod_nonneg (fun i _ => hx i)
  have ha : 0 ≤ (∑ i, x i) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => hx i))
      hmR.le
  have hh :=
    (Real.rpow_inv_le_iff_of_pos hp ha hmR).mp hgm
  simpa only [Real.rpow_natCast] using hh

/-- The positive m-th root of the polynomial degree. -/
def degreeRoot (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ ((m : ℝ)⁻¹)

theorem degreeRoot_pos (m : ℕ) :
    0 < degreeRoot m := by
  unfold degreeRoot
  exact Real.rpow_pos_of_pos (by positivity) _

theorem degreeRoot_pow {m : ℕ} (hm : 0 < m) :
    degreeRoot m ^ m = (m : ℝ) + 1 := by
  have hmR : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  unfold degreeRoot
  rw [← Real.rpow_mul_natCast (by positivity),
    inv_mul_cancel₀ hmR, Real.rpow_one]

/-- Comparison of positive natural powers. -/
theorem le_of_pow_le_pow_nonneg {m : ℕ}
    (hm : 0 < m) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ m ≤ y ^ m) :
    x ≤ y := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (Real.rpow_le_rpow_iff hx hy hmR).mp
  simpa only [Real.rpow_natCast] using h

/-- Product estimate combined with AM-GM. -/
theorem critical_arithmetic_bound {m : ℕ}
    (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ) :
    ∃ q : ℂ, Critical a y q ∧
      degreeRoot m * ‖a - q‖ ≤
        (∑ i, ‖a - y i‖) / (m : ℝ) := by
  obtain ⟨q, hq, hp⟩ :=
    unconditional_product_bound hm a y
  have hg :=
    amgm_fin_pow hm (fun i => ‖a - y i‖)
      (fun i => norm_nonneg _)
  refine ⟨q, hq, ?_⟩
  apply le_of_pow_le_pow_nonneg hm
  · exact mul_nonneg (degreeRoot_pos m).le (norm_nonneg _)
  · positivity
  · rw [mul_pow, degreeRoot_pow hm]
    exact hp.trans hg

/-- Sum of distances from the distinguished root,
    bounded using any reference centre. -/
theorem target_distance_sum_le {m : ℕ}
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) :
    (∑ i, ‖a - y i‖) ≤
      (m : ℝ) * ‖a - c‖ + otherBudget y c := by
  calc
    (∑ i, ‖a - y i‖) ≤
        ∑ i : Fin m, (‖a - c‖ + ‖y i - c‖) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖a - y i‖ = ‖(a - c) + (c - y i)‖ := by
          congr 1
          ring
        _ ≤ ‖a - c‖ + ‖c - y i‖ :=
          norm_add_le _ _
        _ = ‖a - c‖ + ‖y i - c‖ := by
          rw [norm_sub_rev c (y i)]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [otherBudget]

/-- The arithmetic estimate at an arbitrary centre. -/
theorem critical_centre_bound {m : ℕ}
    (hm : 0 < m) (a : ℂ)
    (y : Fin m → ℂ) (c : ℂ) :
    ∃ q : ℂ, Critical a y q ∧
      ((m : ℝ) * degreeRoot m) * ‖a - q‖ ≤
        (m : ℝ) * ‖a - c‖ + otherBudget y c := by
  obtain ⟨q, hq, hb⟩ :=
    critical_arithmetic_bound hm a y
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh := (le_div_iff₀ hmR).mp hb
  refine ⟨q, hq, ?_⟩
  calc
    ((m : ℝ) * degreeRoot m) * ‖a - q‖ =
        (degreeRoot m * ‖a - q‖) * (m : ℝ) := by
      ring
    _ ≤ ∑ i, ‖a - y i‖ := hh
    _ ≤ _ := target_distance_sum_le a y c

/-- Bernoulli's inequality gives the degree comparison. -/
theorem degree_le_mul_degreeRoot {m : ℕ}
    (hm : 0 < m) :
    (m : ℝ) + 1 ≤ (m : ℝ) * degreeRoot m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let n : ℝ := (m : ℝ) + 1
  have hn : 0 < n := by
    dsimp [n]
    positivity
  have ht0 : 0 ≤ (m : ℝ) / n :=
    div_nonneg hmR.le hn.le
  have ht : -1 ≤ (m : ℝ) / n := by
    linarith
  have hb := one_add_mul_sub_le_pow ht m
  have hid :
      1 + (m : ℝ) * ((m : ℝ) / n - 1) =
        1 / n := by
    dsimp [n]
    field_simp
    <;> ring
  rw [hid] at hb
  have hh := mul_le_mul_of_nonneg_right hb hn.le
  have hl : (1 / n) * n = 1 := by
    field_simp
  rw [hl] at hh
  have hp :
      (1 : ℝ) ^ m ≤
        ((m : ℝ) / n * degreeRoot m) ^ m := by
    rw [one_pow, mul_pow, degreeRoot_pow hm]
    exact hh
  have hnonneg : 0 ≤ (m : ℝ) / n * degreeRoot m :=
    mul_nonneg ht0 (degreeRoot_pos m).le
  have hle :=
    le_of_pow_le_pow_nonneg hm
      (by norm_num : (0 : ℝ) ≤ 1)
      hnonneg hp
  have he :
      (m : ℝ) / n * degreeRoot m =
        ((m : ℝ) * degreeRoot m) / n := by
    ring
  rw [he] at hle
  have hc := (le_div_iff₀ hn).mp hle
  simpa [n] using hc

/-- A sufficient condition for the first-variance bound
    at an arbitrary reference centre. -/
theorem borcea_of_near_condition {m : ℕ}
    (hm : 0 < m) (a : ℂ)
    (y : Fin m → ℂ) (c : ℂ)
    (hnear :
      ((m : ℝ) + 1) *
        ((m : ℝ) * ‖a - c‖ + otherBudget y c)
      ≤ ((m : ℝ) * degreeRoot m) *
        totalBudget a y c) :
    BorceaAt a y c := by
  obtain ⟨q, hq, hb⟩ :=
    critical_centre_bound hm a y c
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) * degreeRoot m :=
    mul_pos hmR (degreeRoot_pos m)
  refine ⟨q, hq, ?_⟩
  have hscaled :
      ((m : ℝ) * degreeRoot m) *
        (((m : ℝ) + 1) * ‖q - a‖)
      ≤ ((m : ℝ) * degreeRoot m) *
        totalBudget a y c := by
    calc
      ((m : ℝ) * degreeRoot m) *
          (((m : ℝ) + 1) * ‖q - a‖) =
          ((m : ℝ) + 1) *
            (((m : ℝ) * degreeRoot m) * ‖a - q‖) := by
        rw [norm_sub_rev q a]
        ring
      _ ≤ ((m : ℝ) + 1) *
            ((m : ℝ) * ‖a - c‖ + otherBudget y c) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := hnear
  apply le_of_not_gt
  intro hbad
  exact (not_lt_of_ge hscaled)
    (mul_lt_mul_of_pos_left hbad hpos)

/-- Borcea's bound holds with the target itself
    as the reference centre. -/
theorem borcea_at_target_centre {m : ℕ}
    (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ) :
    BorceaAt a y a := by
  apply borcea_of_near_condition hm
  simp only [sub_self, norm_zero, mul_zero, zero_add,
    totalBudget]
  apply mul_le_mul_of_nonneg_right
    (degree_le_mul_degreeRoot hm)
  unfold otherBudget
  exact Finset.sum_nonneg (fun i _ => norm_nonneg _)

/-- In particular, the conjectured estimate holds when
    the distinguished root is a geometric median. -/
theorem borcea_at_median_target {m : ℕ}
    (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ)
    (_hmedian : IsGeometricMedian a y a) :
    ∃ q : ℂ, Critical a y q ∧
      ‖q - a‖ ≤ totalBudget a y a / ((m : ℝ) + 1) := by
  exact borceaAt_mean (borcea_at_target_centre hm a y)

/-- A strict critical-point exclusion forces
    a strict lower bound on the root product. -/
theorem critical_free_disk_product {m : ℕ}
    (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hex : ∀ q : ℂ, Critical a y q → R < ‖a - q‖) :
    ((m : ℝ) + 1) * R ^ m <
      ∏ i, ‖a - y i‖ := by
  obtain ⟨q, hq, hp⟩ :=
    unconditional_product_bound hm a y
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlt :=
    Real.rpow_lt_rpow hR (hex q hq) hmR
  have hlt' : R ^ m < ‖a - q‖ ^ m := by
    simpa only [Real.rpow_natCast] using hlt
  exact
    (mul_lt_mul_of_pos_left hlt'
      (by positivity : 0 < (m : ℝ) + 1)).trans_le hp

end
end Borcea

#print axioms Borcea.amgm_fin_pow
#print axioms Borcea.degreeRoot_pos
#print axioms Borcea.degreeRoot_pow
#print axioms Borcea.le_of_pow_le_pow_nonneg
#print axioms Borcea.critical_arithmetic_bound
#print axioms Borcea.target_distance_sum_le
#print axioms Borcea.critical_centre_bound
#print axioms Borcea.degree_le_mul_degreeRoot
#print axioms Borcea.borcea_of_near_condition
#print axioms Borcea.borcea_at_target_centre
#print axioms Borcea.borcea_at_median_target
#print axioms Borcea.critical_free_disk_product
