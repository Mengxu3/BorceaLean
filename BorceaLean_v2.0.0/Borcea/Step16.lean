import Borcea.Step15

/-!
# Step 16: intrinsic polynomial formulation of the large-degree results

This interface uses Mathlib's `Polynomial.roots` (a multiset with algebraic
multiplicity), rather than assuming an enumeration of the zeros as input.
The first variance is the infimum of the mean root distance over all complex
centres. The directed Hausdorff distance is the supremum of distances from
roots of the first polynomial to the root set of the second polynomial.

The main theorems apply to arbitrary complex polynomials, including nonmonic
polynomials, in degree at least two. The threshold is existential.
-/

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-- Sum of distances to a centre, counting roots with algebraic multiplicity. -/
def rootBudget16 (p : Polynomial ℂ) (c : ℂ) : ℝ :=
  (p.roots.map (fun z => ‖z - c‖)).sum

/-- Mean distance to a centre, divided by the actual polynomial degree. -/
def rootMean16 (p : Polynomial ℂ) (c : ℂ) : ℝ :=
  rootBudget16 p c / (p.natDegree : ℝ)

/-- First variance (for positive degree). -/
def sigmaOne16 (p : Polynomial ℂ) : ℝ :=
  sInf (Set.range (rootMean16 p))

/-- The underlying set of roots; multiplicities do not affect distances. -/
def rootSet16 (p : Polynomial ℂ) : Set ℂ :=
  {z | z ∈ p.roots}

/-- Distance from a point to the root set of a nonconstant polynomial. -/
def rootDistance16 (q : Polynomial ℂ) (a : ℂ) : ℝ :=
  sInf ((fun w : ℂ => ‖w - a‖) '' rootSet16 q)

/-- One-sided Hausdorff distance from the roots of p to the roots of q.
    The intended domain is pairs of nonconstant complex polynomials. -/
def directedHausdorff16 (p q : Polynomial ℂ) : ℝ :=
  sSup ((rootDistance16 q) '' rootSet16 p)

/-- The distance between a polynomial's roots and its critical points. -/
def criticalHausdorff16 (p : Polynomial ℂ) : ℝ :=
  directedHausdorff16 p p.derivative

/-- The root multiset has precisely the polynomial's degree over ℂ. -/
theorem complex_roots_card16 (p : Polynomial ℂ) : p.roots.card = p.natDegree := by
  have hs : p.Splits (RingHom.id ℂ) := by
    first | exact IsAlgClosed.splits p | exact IsAlgClosed.splits _ _ | exact?
  exact Polynomial.splits_iff_card_roots.mp hs

/-- Every nonconstant complex polynomial has a root in its root multiset. -/
theorem roots_nonempty16 (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ a : ℂ, a ∈ p.roots := by
  classical
  by_contra! hn
  have hz : p.roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr hn
  have hc := complex_roots_card16 p
  rw [hz, Multiset.card_zero] at hc
  omega

/-- Positive degree implies that the polynomial is nonzero. -/
theorem polynomial_ne_zero16 (p : Polynomial ℂ) (hp : 0 < p.natDegree) : p ≠ 0 := by
  intro hz
  simp [hz] at hp

/-- For degree at least two, the derivative has positive degree.
    This is proved from the top nonzero coefficient. -/
theorem derivative_pos_degree16 (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) :
    0 < p.derivative.natDegree := by
  have hp0 := polynomial_ne_zero16 p (by omega)
  have hidx : p.natDegree - 1 + 1 = p.natDegree := by omega
  have hc : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, hidx, Polynomial.coeff_natDegree]
    have hn : p.natDegree ≠ 0 := by omega
    have hcast : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have he : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by
      calc
        ((p.natDegree - 1 : ℕ) : ℂ) + 1 = ((p.natDegree - 1 + 1 : ℕ) : ℂ) := by
          simp only [Nat.cast_add, Nat.cast_one]
        _ = (p.natDegree : ℂ) := congrArg (fun k : ℕ => (k : ℂ)) hidx
    have hcast' : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      rw [he]
      exact hcast
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) hcast'
  have hdeg := Polynomial.le_natDegree_of_ne_zero hc
  omega

/-- On nonzero polynomials membership in the root set is exactly evaluation at zero. -/
theorem mem_rootSet16_iff (p : Polynomial ℂ) (hp : p ≠ 0) (a : ℂ) :
    a ∈ rootSet16 p ↔ p.eval a = 0 := by
  change a ∈ p.roots ↔ p.IsRoot a
  exact Polynomial.mem_roots hp

theorem rootSet16_finite (p : Polynomial ℂ) : (rootSet16 p).Finite := by
  classical
  have he : rootSet16 p = (↑p.roots.toFinset : Set ℂ) := by
    ext a
    simp [rootSet16]
  rw [he]
  exact p.roots.toFinset.finite_toSet

/-- Enumerate a multiset, preserving both the product of linear factors and
    every sum of distances. In particular, multiplicities are not discarded. -/
theorem enumerate_roots16 (s : Multiset ℂ) :
    ∃ m : ℕ, ∃ y : Fin m → ℂ,
      m = s.card ∧
      (s.map (fun z => X - C z)).prod = (∏ i : Fin m, (X - C (y i))) ∧
      ∀ c : ℂ, (s.map (fun z => ‖z - c‖)).sum = otherBudget y c := by
  classical
  refine Multiset.induction_on s ?_ ?_
  · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro c
      simp [otherBudget]
  · intro b s ih
    obtain ⟨m, y, hm, hp, hs⟩ := ih
    refine ⟨m + 1, Fin.cons b y, ?_, ?_, ?_⟩
    · simp only [Multiset.card_cons, hm]
    · simp only [Multiset.map_cons, Multiset.prod_cons, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, hp]
    · intro c
      have hh := hs c
      unfold otherBudget at hh ⊢
      simp only [Multiset.map_cons, Multiset.sum_cons, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, hh]

/-- Single-occurrence erasure singles out any chosen root, including a repeated
    root. The leading coefficient is retained, so p need not be monic. -/
theorem polynomial_labelled16 (p : Polynomial ℂ) (a : ℂ) (ha : a ∈ p.roots) :
    ∃ m : ℕ, ∃ y : Fin m → ℂ,
      m + 1 = p.natDegree ∧
      p = C p.leadingCoeff * targetPolynomial a y ∧
      ∀ c : ℂ, rootBudget16 p c = totalBudget a y c := by
  classical
  have he : a ::ₘ p.roots.erase a = p.roots := Multiset.cons_erase ha
  obtain ⟨m, y, hm, hprod, hsum⟩ := enumerate_roots16 (p.roots.erase a)
  have hcard := congrArg Multiset.card he
  rw [Multiset.card_cons, ← hm, complex_roots_card16 p] at hcard
  refine ⟨m, y, hcard, ?_, ?_⟩
  · calc
      p = C p.leadingCoeff * (p.roots.map (fun z => X - C z)).prod :=
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (complex_roots_card16 p)).symm
      _ = C p.leadingCoeff * targetPolynomial a y := by
        rw [← he, Multiset.map_cons, Multiset.prod_cons, hprod, targetPolynomial]
  · intro c
    unfold rootBudget16 totalBudget
    rw [← he, Multiset.map_cons, Multiset.sum_cons, hsum c]

/-- Transport a critical point through multiplication by a constant. -/
theorem critical_transport16 {m : ℕ} {a : ℂ} {y : Fin m → ℂ}
    {p : Polynomial ℂ} {k w : ℂ}
    (hp : p = C k * targetPolynomial a y) (hw : Critical a y w) :
    p.derivative.eval w = 0 := by
  unfold Critical at hw
  rw [hp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

/-- A budget sum is nonnegative, including for empty multisets. -/
theorem multiset_budget_nonneg16 (s : Multiset ℂ) (c : ℂ) :
    0 ≤ (s.map (fun z => ‖z - c‖)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro b s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonneg (norm_nonneg _) ih

theorem rootMean_nonneg16 (p : Polynomial ℂ) (c : ℂ) : 0 ≤ rootMean16 p c := by
  unfold rootMean16 rootBudget16
  exact div_nonneg (multiset_budget_nonneg16 p.roots c) (by positivity)

theorem rootMean_bddBelow16 (p : Polynomial ℂ) : BddBelow (Set.range (rootMean16 p)) := by
  refine ⟨0, ?_⟩
  rintro r ⟨c, rfl⟩
  exact rootMean_nonneg16 p c

theorem sigmaOne_nonneg16 (p : Polynomial ℂ) : 0 ≤ sigmaOne16 p := by
  unfold sigmaOne16
  apply le_csInf (show (Set.range (rootMean16 p)).Nonempty from
    ⟨rootMean16 p 0, ⟨0, rfl⟩⟩)
  rintro r ⟨c, rfl⟩
  exact rootMean_nonneg16 p c

/-- A minimizing centre gives the value of the first variance. -/
theorem sigmaOne_eq_minimizer16 (p : Polynomial ℂ) (c : ℂ)
    (hc : ∀ b : ℂ, rootMean16 p c ≤ rootMean16 p b) :
    sigmaOne16 p = rootMean16 p c := by
  unfold sigmaOne16
  apply le_antisymm
  · exact csInf_le (rootMean_bddBelow16 p) ⟨c, rfl⟩
  · apply le_csInf (show (Set.range (rootMean16 p)).Nonempty from
      ⟨rootMean16 p c, ⟨c, rfl⟩⟩)
    rintro r ⟨b, rfl⟩
    exact hc b

/-- Existence of a geometric median, proved by minimizing on a sufficiently
    large closed ball. The infimum in sigmaOne16 is therefore a minimum. -/
theorem sigmaOne_attained16 (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ c : ℂ, sigmaOne16 p = rootMean16 p c ∧
      ∀ b : ℂ, rootMean16 p c ≤ rootMean16 p b := by
  obtain ⟨a, ha⟩ := roots_nonempty16 p hp
  obtain ⟨m, y, hm, hf, hb⟩ := polynomial_labelled16 p a ha
  have hcont : Continuous (rootBudget16 p) := by
    have he : rootBudget16 p = totalBudget a y := funext hb
    rw [he]
    unfold totalBudget
    exact (show Continuous (fun c : ℂ => ‖a - c‖) by fun_prop).add
      (otherBudget_continuous7 y)
  let R : ℝ := rootBudget16 p 0 + ‖a‖ + 1
  have hR : 0 ≤ R := by
    dsimp [R]
    have hn : 0 ≤ rootBudget16 p 0 := multiset_budget_nonneg16 p.roots 0
    linarith [norm_nonneg a]
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall] using hR
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0, hzero⟩ hcont.continuousOn
  have hglobal : ∀ b : ℂ, rootBudget16 p c ≤ rootBudget16 p b := by
    intro b
    by_cases hball : b ∈ Metric.closedBall (0 : ℂ) R
    · exact hmin hball
    · have hbR : R < ‖b‖ := by
        apply lt_of_not_ge
        intro hh
        apply hball
        simpa [Metric.mem_closedBall, dist_eq_norm] using hh
      have ht : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
        calc
          ‖b‖ = ‖a - (a - b)‖ := by congr 1 <;> ring
          _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      have hlow : ‖a - b‖ ≤ rootBudget16 p b := by
        rw [hb b, totalBudget]
        linarith [otherBudget_nonneg_step6 y b]
      have h0 : rootBudget16 p 0 ≤ rootBudget16 p b := by
        dsimp [R] at hbR
        linarith
      exact (hmin hzero).trans h0
  have hmean : ∀ b : ℂ, rootMean16 p c ≤ rootMean16 p b := by
    intro b
    unfold rootMean16
    exact div_le_div_of_nonneg_right (hglobal b) (by positivity)
  exact ⟨c, sigmaOne_eq_minimizer16 p c hmean, hmean⟩

/-- The set of possible distances to roots is bounded below by zero. -/
theorem rootDistances_bddBelow16 (q : Polynomial ℂ) (a : ℂ) :
    BddBelow ((fun w : ℂ => ‖w - a‖) '' rootSet16 q) := by
  refine ⟨0, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact norm_nonneg _

theorem rootDistance_le16 (q : Polynomial ℂ) {a w : ℂ} (hw : w ∈ q.roots) :
    rootDistance16 q a ≤ ‖w - a‖ := by
  unfold rootDistance16
  exact csInf_le (rootDistances_bddBelow16 q a) ⟨w, hw, rfl⟩

theorem rootDistance_nonneg16 (q : Polynomial ℂ) (hq : 0 < q.natDegree) (a : ℂ) :
    0 ≤ rootDistance16 q a := by
  obtain ⟨w, hw⟩ := roots_nonempty16 q hq
  unfold rootDistance16
  apply le_csInf (show ((fun w : ℂ => ‖w - a‖) '' rootSet16 q).Nonempty from
    ⟨‖w - a‖, ⟨w, hw, rfl⟩⟩)
  rintro r ⟨z, hz, rfl⟩
  exact norm_nonneg _

/-- An infimum of distances is attained at a root of a nonconstant polynomial. -/
theorem rootDistance_attained16 (q : Polynomial ℂ) (hq : 0 < q.natDegree) (a : ℂ) :
    ∃ w : ℂ, w ∈ q.roots ∧ rootDistance16 q a = ‖w - a‖ := by
  classical
  obtain ⟨z, hz⟩ := roots_nonempty16 q hq
  have hne : q.roots.toFinset.Nonempty := ⟨z, by simpa using hz⟩
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hne (fun t : ℂ => ‖t - a‖)
  have hwr : w ∈ q.roots := by simpa using hw
  refine ⟨w, hwr, le_antisymm (rootDistance_le16 q hwr) ?_⟩
  unfold rootDistance16
  apply le_csInf (show ((fun t : ℂ => ‖t - a‖) '' rootSet16 q).Nonempty from
    ⟨‖w - a‖, ⟨w, hwr, rfl⟩⟩)
  rintro r ⟨t, ht, rfl⟩
  have htf : t ∈ q.roots.toFinset := by simpa [rootSet16] using ht
  rw [← he]
  exact Finset.inf'_le _ htf

/-- The supremum defining the directed Hausdorff distance is a maximum. -/
theorem directedHausdorff_attained16 (p q : Polynomial ℂ)
    (hp : 0 < p.natDegree) :
    ∃ a : ℂ, a ∈ p.roots ∧ directedHausdorff16 p q = rootDistance16 q a := by
  classical
  obtain ⟨z, hz⟩ := roots_nonempty16 p hp
  have hne : p.roots.toFinset.Nonempty := ⟨z, by simpa using hz⟩
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hne (rootDistance16 q)
  have har : a ∈ p.roots := by simpa using ha
  have hupper : BddAbove (rootDistance16 q '' rootSet16 p) :=
    ((rootSet16_finite p).image (rootDistance16 q)).bddAbove
  refine ⟨a, har, ?_⟩
  unfold directedHausdorff16
  apply le_antisymm
  · apply csSup_le (show (rootDistance16 q '' rootSet16 p).Nonempty from
      ⟨rootDistance16 q a, ⟨a, har, rfl⟩⟩)
    rintro r ⟨b, hb, rfl⟩
    have hbf : b ∈ p.roots.toFinset := by simpa [rootSet16] using hb
    rw [← he]
    exact Finset.le_sup' _ hbf
  · exact le_csSup hupper ⟨a, har, rfl⟩

theorem criticalHausdorff_nonneg16 (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) :
    0 ≤ criticalHausdorff16 p := by
  obtain ⟨a, ha, he⟩ := directedHausdorff_attained16 p p.derivative (by omega)
  unfold criticalHausdorff16
  rw [he]
  exact rootDistance_nonneg16 p.derivative (derivative_pos_degree16 p hp) a

/-- A pointwise Borcea witness for an arbitrary polynomial from the labelled
    large-degree theorem. The witness is an actual zero of p'. -/
theorem polynomial_borceaAt16 (M : ℕ)
    (hM : ∀ m : ℕ, M ≤ m → BorceaDegree m)
    (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (hlarge : M + 1 ≤ p.natDegree)
    (a c : ℂ) (ha : p.eval a = 0) :
    ∃ w : ℂ, p.derivative.eval w = 0 ∧ ‖w - a‖ ≤ rootMean16 p c := by
  have hp0 := polynomial_ne_zero16 p (by omega)
  have har : a ∈ p.roots := (Polynomial.mem_roots hp0).2 ha
  obtain ⟨m, y, hm, hf, hb⟩ := polynomial_labelled16 p a har
  obtain ⟨w, hw, hbound⟩ := borceaAt_mean (hM m (by omega) a y c)
  refine ⟨w, critical_transport16 hf hw, ?_⟩
  have hn : (p.natDegree : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm.symm
  rw [rootMean16, hb c, hn]
  exact hbound

/-- Intrinsic Gershgorin-disc theorem in division-free form. It quantifies over
    every complex polynomial, every root and every reference centre. -/
theorem large_degree_polynomial_gc16 :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : Polynomial ℂ, N ≤ p.natDegree →
      ∀ a c : ℂ, p.eval a = 0 →
        ∃ w : ℂ, p.derivative.eval w = 0 ∧
          ‖(p.natDegree : ℂ) * w - ((p.natDegree - 1 : ℕ) : ℂ) * a - c‖ ≤
            ((p.roots.erase a).map (fun z => ‖z - c‖)).sum := by
  classical
  obtain ⟨M, hM⟩ := eventuallyGC15
  refine ⟨max 2 (M + 1), le_max_left _ _, ?_⟩
  intro p hp a c ha
  have htwo : 2 ≤ p.natDegree := (le_max_left 2 (M + 1)).trans hp
  have hlarge : M + 1 ≤ p.natDegree := (le_max_right 2 (M + 1)).trans hp
  have har : a ∈ p.roots := (Polynomial.mem_roots
    (polynomial_ne_zero16 p (by omega))).2 ha
  have he : a ::ₘ p.roots.erase a = p.roots := Multiset.cons_erase har
  obtain ⟨m, y, hm, hf, hb⟩ := polynomial_labelled16 p a har
  obtain ⟨w, hw, hbound⟩ := hM m (by omega) a y c
  refine ⟨w, critical_transport16 hf hw, ?_⟩
  have hn : (p.natDegree : ℂ) = (m : ℂ) + 1 := by exact_mod_cast hm.symm
  have hsub : p.natDegree - 1 = m := by omega
  have hs : ((p.roots.erase a).map (fun z => ‖z - c‖)).sum = otherBudget y c := by
    have hh := hb c
    unfold rootBudget16 totalBudget at hh
    rw [← he, Multiset.map_cons, Multiset.sum_cons] at hh
    linarith
  rw [hn, hsub, hs]
  exact hbound

/-- Intrinsic all-centres version of the large-degree first-variance theorem. -/
theorem large_degree_polynomial_pointwise16 :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : Polynomial ℂ, N ≤ p.natDegree →
      ∀ a c : ℂ, p.eval a = 0 →
        ∃ w : ℂ, p.derivative.eval w = 0 ∧ ‖w - a‖ ≤ rootMean16 p c := by
  obtain ⟨M, hM⟩ := eventuallyBorcea15
  refine ⟨max 2 (M + 1), le_max_left _ _, ?_⟩
  intro p hp a c ha
  exact polynomial_borceaAt16 M hM p ((le_max_left 2 (M + 1)).trans hp)
    ((le_max_right 2 (M + 1)).trans hp) a c ha

/-- Pass from pointwise witnesses at every centre to h(p,p') ≤ sigma_1(p).
    This lemma has no distinct-root or positive-variance assumption. -/
theorem hausdorff_of_pointwise16 (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    (h : ∀ a c : ℂ, p.eval a = 0 →
      ∃ w : ℂ, p.derivative.eval w = 0 ∧ ‖w - a‖ ≤ rootMean16 p c) :
    criticalHausdorff16 p ≤ sigmaOne16 p := by
  have hp0 := polynomial_ne_zero16 p (by omega)
  have hD0 := polynomial_ne_zero16 p.derivative (derivative_pos_degree16 p hp)
  obtain ⟨c, hc, hmin⟩ := sigmaOne_attained16 p (by omega)
  obtain ⟨a, ha, hmax⟩ := directedHausdorff_attained16 p p.derivative (by omega)
  have haz : p.eval a = 0 := (Polynomial.mem_roots hp0).1 ha
  obtain ⟨w, hw, hbound⟩ := h a c haz
  have hwr : w ∈ p.derivative.roots := (Polynomial.mem_roots hD0).2 hw
  unfold criticalHausdorff16
  rw [hmax, hc]
  exact (rootDistance_le16 p.derivative hwr).trans hbound

/-- MAIN THEOREM: Borcea's first variance conjecture in sufficiently large
    degree, expressed directly using Mathlib polynomials and their root sets. -/
theorem large_degree_first_variance16 :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : Polynomial ℂ, N ≤ p.natDegree →
      criticalHausdorff16 p ≤ sigmaOne16 p := by
  obtain ⟨N, hN, h⟩ := large_degree_polynomial_pointwise16
  exact ⟨N, hN, fun p hp => hausdorff_of_pointwise16 p (hN.trans hp) (h p hp)⟩

/-- Same theorem with h(p,p') written explicitly. -/
theorem large_degree_hausdorff_borcea16 :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : Polynomial ℂ, N ≤ p.natDegree →
      directedHausdorff16 p p.derivative ≤ sigmaOne16 p :=
  large_degree_first_variance16

/-- The zero-variance case is included: no division by sigmaOne16 is used. -/
theorem large_degree_zero_variance16 :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : Polynomial ℂ, N ≤ p.natDegree →
      sigmaOne16 p = 0 → criticalHausdorff16 p = 0 := by
  obtain ⟨N, hN, h⟩ := large_degree_first_variance16
  refine ⟨N, hN, ?_⟩
  intro p hp hz
  have hh := h p hp
  rw [hz] at hh
  exact le_antisymm hh (criticalHausdorff_nonneg16 p (hN.trans hp))

end
end Borcea

#print axioms Borcea.complex_roots_card16
#print axioms Borcea.roots_nonempty16
#print axioms Borcea.polynomial_ne_zero16
#print axioms Borcea.derivative_pos_degree16
#print axioms Borcea.mem_rootSet16_iff
#print axioms Borcea.rootSet16_finite
#print axioms Borcea.enumerate_roots16
#print axioms Borcea.polynomial_labelled16
#print axioms Borcea.critical_transport16
#print axioms Borcea.multiset_budget_nonneg16
#print axioms Borcea.rootMean_nonneg16
#print axioms Borcea.rootMean_bddBelow16
#print axioms Borcea.sigmaOne_nonneg16
#print axioms Borcea.sigmaOne_eq_minimizer16
#print axioms Borcea.sigmaOne_attained16
#print axioms Borcea.rootDistances_bddBelow16
#print axioms Borcea.rootDistance_le16
#print axioms Borcea.rootDistance_nonneg16
#print axioms Borcea.rootDistance_attained16
#print axioms Borcea.directedHausdorff_attained16
#print axioms Borcea.criticalHausdorff_nonneg16
#print axioms Borcea.polynomial_borceaAt16
#print axioms Borcea.large_degree_polynomial_gc16
#print axioms Borcea.large_degree_polynomial_pointwise16
#print axioms Borcea.hausdorff_of_pointwise16
#print axioms Borcea.large_degree_first_variance16
#print axioms Borcea.large_degree_hausdorff_borcea16
#print axioms Borcea.large_degree_zero_variance16
