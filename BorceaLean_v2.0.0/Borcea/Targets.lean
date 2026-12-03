import Borcea.Core

/-!
# Target theorems and the counterexample reduction

Definitions of open goals are NOT proofs of them. In particular nothing in
this file asserts the large-degree theorem or any of its analytic scale lemmas.
-/

namespace Borcea

/-- The full stronger conjecture, for degree at least two. -/
def FullGC : Prop := ∀ m : ℕ, 1 ≤ m → GCdegree m

/-- The full first-variance conjecture, in the labelled witness formulation. -/
def FullBorcea : Prop := ∀ m : ℕ, 1 ≤ m → BorceaDegree m

/-- Some threshold exists; `m` is one less than the polynomial degree. -/
def EventuallyGC : Prop := ∃ M : ℕ, ∀ m : ℕ, M ≤ m → GCdegree m

def EventuallyBorcea : Prop := ∃ M : ℕ, ∀ m : ℕ, M ≤ m → BorceaDegree m

/-- Counterexamples exist at arbitrarily large degrees. -/
def UnboundedCounterexamples : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ ¬ GCdegree m

theorem fullGC_implies_fullBorcea (h : FullGC) : FullBorcea := by
  intro m hm
  exact gcDegree_implies_borceaDegree (h m hm)

theorem eventuallyGC_implies_eventuallyBorcea (h : EventuallyGC) : EventuallyBorcea := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun m hm => gcDegree_implies_borceaDegree (hM m hm)⟩

/-- The exact logical reduction used at the start/end of manuscript §5. -/
theorem eventuallyGC_iff_not_unbounded : EventuallyGC ↔ ¬ UnboundedCounterexamples := by
  classical
  constructor
  · rintro ⟨M, hM⟩ hbad
    obtain ⟨m, hm, hnot⟩ := hbad M
    exact hnot (hM m hm)
  · intro h
    by_contra hn
    apply h
    intro M
    by_contra hM
    apply hn
    refine ⟨M, ?_⟩
    intro m hm
    by_contra hbad
    exact hM ⟨m, hm, hbad⟩

/-- An explicit finite-degree obligation. Combined with a threshold proof,
    it suffices for the all-degree conjecture. -/
theorem fullGC_of_finite_and_eventual (M : ℕ)
    (hsmall : ∀ m : ℕ, 1 ≤ m → m < M → GCdegree m)
    (hlarge : ∀ m : ℕ, M ≤ m → GCdegree m) : FullGC := by
  intro m hm
  by_cases h : m < M
  · exact hsmall m hm h
  · exact hlarge m (Nat.le_of_not_gt h)

/-- If failures can be propagated to arbitrary degrees, eventual validity
    would imply full validity. This propagation hypothesis is OPEN. -/
theorem fullGC_of_eventual_and_propagation (h : EventuallyGC)
    (propagate : ∀ m : ℕ, 1 ≤ m → ¬ GCdegree m → UnboundedCounterexamples) :
    FullGC := by
  classical
  intro m hm
  by_contra hbad
  exact (eventuallyGC_iff_not_unbounded.mp h) (propagate m hm hbad)

/-- The manuscript's main large-degree result, as an unproved target. -/
def LargeDegreeGoal : Prop := EventuallyGC

/-- The main quartic result (inequality only; equality cases are separate). -/
def QuarticGoal : Prop := BorceaDegree 3

/-- The manuscript's permanent/local-polynomial lemma, as an unproved target. -/
def LocalPolynomialGoal : Prop :=
  ∀ (d : ℕ) (P : Polynomial ℂ), 1 ≤ d → P.Monic → P.natDegree = d →
    P.eval 1 = 0 → ∃ q : ℂ, (P + P.derivative).eval q = 0 ∧
      ‖q‖ ≤ (d : ℝ) - 1 ∧ (3 ≤ d → ‖q‖ < (d : ℝ) - 1)

end Borcea
