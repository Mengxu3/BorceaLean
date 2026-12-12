import Borcea.Step6

/-!
# Repeated selections and polynomials supported on at most two sites

All results hold with multiplicities and with an arbitrary reference centre.
When all other roots are at b, we also identify a nearest critical point and
prove equality at the geometric median b. The last theorem isolates the
remaining cases of the labelled first-variance inequality.
-/

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

variable {m : ℕ}

/-- A selected zero is critical precisely when the tuple supplies a second copy. -/
theorem critical_target_iff_repeated (a : ℂ) (y : Fin m → ℂ) :
    Critical a y a ↔ ∃ i, y i = a := by
  constructor
  · intro h
    unfold Critical at h
    rw [derivative_at_target] at h
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, hi⟩
    exact repeated_target_critical a y i hi

/-- A single summand is no greater than the sum of the other-root distances. -/
theorem other_root_le_budget (y : Fin m → ℂ) (c : ℂ) (i : Fin m) :
    ‖y i - c‖ ≤ otherBudget y c := by
  unfold otherBudget
  exact Finset.single_le_sum (fun j _ => norm_nonneg (y j - c)) (Finset.mem_univ i)

/-- The repeated-root witness also satisfies the stronger disc inequality. -/
theorem repeated_target_gershgorin (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (i : Fin m) (hi : y i = a) : GershgorinAt a y c := by
  refine ⟨a, repeated_target_critical a y i hi, ?_⟩
  rw [show ((m : ℂ) + 1) * a - (m : ℂ) * a - c = a - c by ring]
  simpa only [hi] using other_root_le_budget y c i

/-- At the centre b the total budget is exactly the separation of the sites. -/
theorem coincident_others_budget (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = b) : totalBudget a y b = ‖b - a‖ := by
  rw [norm_sub_rev b a]
  simp [totalBudget, otherBudget, hy]

/-- With at least one copy of b, the point b is a geometric median. -/
theorem coincident_others_median (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = b) : IsGeometricMedian a y b := by
  intro c
  have h : ‖b - c‖ ≤ otherBudget y c := by
    simpa only [hy] using other_root_le_budget y c ⟨0, hm⟩
  rw [coincident_others_budget a b y hy]
  calc
    ‖b - a‖ = ‖(b - c) + (c - a)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖b - c‖ + ‖c - a‖ := norm_add_le _ _
    _ ≤ otherBudget y c + ‖c - a‖ := add_le_add_right h _
    _ = totalBudget a y c := by rw [totalBudget, norm_sub_rev c a, add_comm]

/-- The critical point off b, written without division. This remains true when a = b. -/
theorem coincident_others_critical (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = b) :
    ∃ w, Critical a y w ∧ ((m : ℂ) + 1) * (w - a) = b - a := by
  have hz : otherBudget y b = 0 := by simp [otherBudget, hy]
  obtain ⟨w, hw, h⟩ := gc_zero_budget hm a y b hz
  rw [hz] at h
  have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  exact ⟨w, hw, by rw [displacement_identity m a w b, he, zero_add]⟩

/-- Differentiating the two powers describes all critical points, including b. -/
theorem coincident_others_derivative (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = b) (z : ℂ) :
    (targetPolynomial a y).derivative.eval z =
      (((m : ℂ) + 1) * (z - a) - (b - a)) * (z - b) ^ (m - 1) := by
  have hp : targetPolynomial a y = (X - C a) * (X - C b) ^ m := by
    simp [targetPolynomial, hy, Finset.prod_const]
  have hpow : (z - b) ^ m = (z - b) ^ (m - 1) * (z - b) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
    Polynomial.derivative_X_sub_C_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, one_mul]
  rw [hpow]
  ring

/-- The minimum critical distance, multiplied by the degree, is the minimum
total budget. This is an equality statement, with witnesses for both minima. -/
theorem coincident_others_sharp (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (hy : ∀ i, y i = b) :
    IsGeometricMedian a y b ∧ ∃ w, Critical a y w ∧
      ((m : ℝ) + 1) * ‖w - a‖ = totalBudget a y b ∧
      ∀ z, Critical a y z → ‖w - a‖ ≤ ‖z - a‖ := by
  obtain ⟨w, hw, he⟩ := coincident_others_critical hm a b y hy
  have hdist : ((m : ℝ) + 1) * ‖w - a‖ = ‖b - a‖ := by
    rw [← degree_norm, he]
  refine ⟨coincident_others_median hm a b y hy, w, hw,
    hdist.trans (coincident_others_budget a b y hy).symm, ?_⟩
  intro z hz
  by_cases hzb : z = b
  · subst z
    rw [← hdist]
    have hr : 0 ≤ (m : ℝ) * ‖w - a‖ := by positivity
    linarith
  · unfold Critical at hz
    rw [coincident_others_derivative hm a b y hy z] at hz
    have hz' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (pow_ne_zero _ (sub_ne_zero.mpr hzb)))
    have hwz : w - a = z - a :=
      mul_left_cancel₀ (degree_complex_ne_zero m) (he.trans hz'.symm)
    exact le_of_eq (congrArg (fun u : ℂ => ‖u‖) hwz)

/-- Arbitrary multiplicities on a subset of {a,b} satisfy the stronger disc bound. -/
theorem gershgorinAt_two_sites (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (c : ℂ) (hy : ∀ i, y i = a ∨ y i = b) : GershgorinAt a y c := by
  by_cases h : ∃ i, y i = a
  · obtain ⟨i, hi⟩ := h
    exact repeated_target_gershgorin a y c i hi
  have hu : ∀ i, y i = b := fun i => (hy i).resolve_left (fun hi => h ⟨i, hi⟩)
  obtain ⟨w, hw, he⟩ := coincident_others_critical hm a b y hu
  refine ⟨w, hw, ?_⟩
  have hd : ((m : ℂ) + 1) * w - (m : ℂ) * a - c = b - c := by
    linear_combination he
  rw [hd]
  simpa only [hu] using other_root_le_budget y c ⟨0, hm⟩

/-- The two-site case of the first variance conjecture at every centre. -/
theorem borceaAt_two_sites (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (c : ℂ) (hy : ∀ i, y i = a ∨ y i = b) : BorceaAt a y c :=
  gershgorinAt_implies_borceaAt (gershgorinAt_two_sites hm a b y c hy)

/-- The simple-target equality family, without any restriction on the centre. -/
theorem borceaAt_coincident_others (hm : 0 < m) (a b : ℂ) (y : Fin m → ℂ)
    (c : ℂ) (hy : ∀ i, y i = b) : BorceaAt a y c :=
  borceaAt_two_sites hm a b y c (fun i => Or.inr (hy i))

/-- Any failure has a simple target, at least three locations, and a centre
distinct from the target. Multiplicities among the other roots remain allowed. -/
theorem borcea_counterexample_sites (hm : 0 < m) (a : ℂ) (y : Fin m → ℂ)
    (c : ℂ) (h : ¬ BorceaAt a y c) :
    (∀ i, y i ≠ a) ∧ (∃ i j, y i ≠ y j) ∧ c ≠ a := by
  refine ⟨fun i hi => h (repeated_target_borcea a y c i hi), ?_, ?_⟩
  · by_contra! he
    let i : Fin m := ⟨0, hm⟩
    exact h (borceaAt_coincident_others hm a (y i) y c (fun j => he j i))
  · intro he
    subst c
    exact h (borcea_at_target_centre hm a y)

/-- Degree by degree it suffices to treat just the cases in the preceding reduction. -/
theorem borceaDegree_iff_simple_three_sites (hm : 0 < m) :
    BorceaDegree m ↔ ∀ (a : ℂ) (y : Fin m → ℂ) (c : ℂ),
      (∀ i, y i ≠ a) → (∃ i j, y i ≠ y j) → c ≠ a → BorceaAt a y c := by
  constructor
  · exact fun h a y c _ _ _ => h a y c
  · intro h a y c
    by_contra hbad
    obtain ⟨ha, hy, hc⟩ := borcea_counterexample_sites hm a y c hbad
    exact hbad (h a y c ha hy hc)

end
end Borcea
