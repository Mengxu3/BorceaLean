import Borcea.FarNearAll
import Borcea.FarOriginOne
import Borcea.FarFiniteZero

/-!
# The remaining rank list

The zeroth and first ranks have their own proofs. Every other
admissible rank needs a plan from the supplied list.
-/
namespace Borcea.Far
open FiniteSplit

def higherRanks := finiteRanks.filter (fun p => decide (2 ≤ p.2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem higherRanks_count : higherRanks.length = 396 := by decide +kernel

theorem finite_of_higher_plans {disk : DiskTest} (hd : DiskSound disk)
    (ok : ∀ m k, (m,k) ∈ higherRanks → PlanOK disk m k) :
    ∀ m k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
      d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖ := by
  intro m k h hr d hlo hhi
  have hm : 6 ≤ m := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
    simp only [Prod.mk.injEq] at hj
    omega
  by_cases hk₀ : k = 0
  · subst k
    exact d.zero_rank hm hlo
  by_cases hk₁ : k = 1
  · subst k
    exact d.one_rank hm hlo hhi
  have hmem : (m,k) ∈ higherRanks :=
    List.mem_filter.mpr ⟨hr,decide_eq_true (show 2 ≤ k by omega)⟩
  obtain ⟨plan,hp⟩ := ok m k hmem
  have hh : m-k = h := by have := d.size; omega
  rw [hh] at hp
  exact (d.checked_plan hlo hhi hd hp).sound

theorem finite_of_higher_list {disk : DiskTest} (hd : DiskSound disk)
    {l : List (ℕ × ℕ)} (he : higherRanks = l) (ok : AllPlans disk l) :
    ∀ m k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
      d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖ := by
  apply finite_of_higher_plans hd
  intro m k h
  exact ok.apply (he ▸ h)

end Borcea.Far
