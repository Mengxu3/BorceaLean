import Borcea.MainStatements
import Borcea.AllDegrees
import Borcea.Pointwise

/-! # Proofs of the two main statements

Both results use the exclusion of the same normalized configuration.
See Borcea.Consequences for the multiset formulation of equality. -/

open Polynomial
namespace Borcea

/-- The first variance inequality in every degree. -/
theorem borcea_first_variance : FirstVariance :=
  first_variance_iff_full.mpr (fun _ hm => degree_of_exclusion hm Residual.impossible)

/-- Theorem B, including zero variance. -/
theorem equality_at_root : EqualityAtRoot :=
  fun p hp _ ha => pointwise_sharp_of_exclusion p hp ha Residual.impossible

/-- Theorem A with all quantifiers expanded and no project definitions in the bound. -/
theorem borcea_first_variance_explicit : FirstVarianceExplicit := by
  intro p hp a ha
  have ha' : a ∈ rootSet p :=
    (mem_rootSet16_iff p (polynomial_ne_zero16 p (by omega)) a).mpr ha
  have hd := derivative_pos_degree16 p hp
  obtain ⟨w, hw, he⟩ := rootDistance_attained16 _ hd a
  have hh : ‖w-a‖ ≤ sigmaOne p := by
    rw [← he]
    apply le_trans _ (borcea_first_variance p hp)
    exact le_csSup ((rootSet16_finite p).image (rootDistance p.derivative)).bddAbove
      ⟨a, ha', rfl⟩
  exact ⟨w, (Polynomial.mem_roots (polynomial_ne_zero16 _ hd)).mp hw,
    fun c => hh.trans (csInf_le (rootMean_bddBelow16 p) ⟨c, rfl⟩)⟩

end Borcea
