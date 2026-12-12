import Borcea.Proofs
import Borcea.From32
import Borcea.EqualityZero
import Borcea.CoincidentOthers
import Borcea.RegularPolygon

/-! # Applications to a given polynomial and its multiset of roots -/
open Polynomial
namespace Borcea

/-- The directed distance from the zeros of a polynomial to its critical
points is at most the first absolute moment about a geometric median. -/
theorem first_variance (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) :
    criticalHausdorff p ≤ sigmaOne p :=
  borcea_first_variance p hp

/-- Each root admits one critical point satisfying the bound for every
centre at once. Multiplicities enter through the multiset of roots. -/
theorem first_variance_at_root (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ w : ℂ, p.derivative.eval w = 0 ∧ ‖w-a‖ ≤ sigmaOne p ∧
      ∀ c : ℂ, ‖w-a‖ ≤ rootMean p c := by
  obtain ⟨w, hw, h⟩ := borcea_first_variance_explicit p hp a ha
  exact ⟨w, hw, le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨c, rfl⟩
    exact h c), h⟩

/-- The pointwise assertion using only polynomial and multiset notation. -/
theorem first_variance_explicit (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ w : ℂ, p.derivative.eval w = 0 ∧
      ∀ c : ℂ, ‖w - a‖ ≤ (p.roots.map (fun z => ‖z - c‖)).sum / (p.natDegree : ℝ) := by
  obtain ⟨w,hw,_,hc⟩ := first_variance_at_root p hp ha
  exact ⟨w,hw,hc⟩

theorem all_labelled_degrees : FullBorcea :=
  first_variance_iff_full.mp borcea_first_variance


/-- The exact equality classification at the selected root. This includes
a pure power as the common degenerate case. -/
theorem first_variance_eq_iff (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) :
    rootDistance p.derivative a = sigmaOne p ↔
      (∃ b c : ℂ, p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
      (∃ d : ℂ, p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) :=
  equality_at_root p hp a ha

/-- With positive first variance the two forms give respectively a
regular polygon and a simple selected root with all other roots equal. -/
theorem first_variance_eq_iff_of_pos (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) (hpos : 0 < sigmaOne p) :
    rootDistance p.derivative a = sigmaOne p ↔
      (∃ b c : ℂ, c ≠ 0 ∧ p = C p.leadingCoeff * ((X - C b)^p.natDegree - C c)) ∨
      (∃ d : ℂ, d ≠ a ∧ p = C p.leadingCoeff * ((X - C a)*(X - C d)^(p.natDegree-1))) := by
  rw [first_variance_eq_iff p hp ha]
  have hn := mt (sigmaOne_eq_zero_iff p hp).mpr hpos.ne'
  constructor
  · rintro (⟨b,c,h⟩|⟨d,h⟩)
    · refine Or.inl ⟨b,c,?_,h⟩
      rintro rfl
      exact hn ⟨b,by simpa using h⟩
    · refine Or.inr ⟨d,?_,h⟩
      intro hd
      subst a
      apply hn
      refine ⟨d,?_⟩
      rwa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree)] at h
  · rintro (⟨b,c,_,h⟩|⟨d,_,h⟩)
    · exact Or.inl ⟨b,c,h⟩
    · exact Or.inr ⟨d,h⟩

/-- The statement of the main theorem for a single specified root. -/
theorem first_variance_pointwise (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) : rootDistance p.derivative a ≤ sigmaOne p := by
  obtain ⟨w,hw,h,_⟩ := first_variance_at_root p hp ha
  have hne := polynomial_ne_zero16 p.derivative (derivative_pos_degree16 p hp)
  exact (rootDistance_le16 p.derivative ((Polynomial.mem_roots hne).mpr hw)).trans h

/-- Equality in the language of root multisets. In the first case the selected
vertex corresponds to the root of unity 1. In the second it occurs exactly once. -/
theorem first_variance_eq_iff_roots (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {a : ℂ} (ha : p.eval a = 0) (hpos : 0 < sigmaOne p) :
    rootDistance p.derivative a = sigmaOne p ↔
      (∃ b : ℂ, a ≠ b ∧ p.roots =
        (Polynomial.nthRoots p.natDegree (1 : ℂ)).map (fun u => b + (a-b)*u)) ∨
      (p.rootMultiplicity a = 1 ∧ ∃ d : ℂ, d ≠ a ∧
        p.roots = {a} + Multiset.replicate (p.natDegree - 1) d) := by
  rw [first_variance_eq_iff_of_pos p hp ha hpos, regular_polygon_iff p hp ha,
    coincident_others_iff p hp]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,hd,he⟩
    exact ⟨coincident_others_simple p hd he,d,hd,he⟩
  · exact And.right

end Borcea
