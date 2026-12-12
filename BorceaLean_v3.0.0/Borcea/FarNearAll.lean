import Borcea.FarNearReplay
import Borcea.FarFiniteRanks

/-!
# From subdivision certificates to the entire finite comparison

Only the ranks in the proved list require a certificate. For each
rank, the split's size identity determines the third dimension h.
-/
namespace Borcea.Far
open FiniteSplit

def PlanOK (disk : DiskTest) (m k : ℕ) : Prop :=
  ∃ plan : Plan, Box.check_plan disk m k (m-k) plan = true

theorem finite_of_plans {disk : DiskTest} (hd : DiskSound disk)
    (ok : ∀ m k, (m,k) ∈ finiteRanks → PlanOK disk m k) :
    ∀ m k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
      d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖ := by
  intro m k h hr d hlo hhi
  obtain ⟨plan,hp⟩ := ok m k hr
  have hh : m-k = h := by have := d.size; omega
  rw [hh] at hp
  exact (d.checked_plan hlo hhi hd hp).sound

/-- Prove each entry independently, then concatenate the statements
using a conjunction for each rank. -/
def AllPlans (disk : DiskTest) : List (ℕ × ℕ) → Prop
  | [] => True
  | (m,k)::l => PlanOK disk m k ∧ AllPlans disk l

theorem AllPlans.apply {disk : DiskTest} {l : List (ℕ × ℕ)}
    (ok : AllPlans disk l) {m k : ℕ} (h : (m,k) ∈ l) : PlanOK disk m k := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    obtain ⟨a,b⟩ := i
    rw [AllPlans] at ok
    rcases List.mem_cons.mp h with he | hr
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ok.1
    · exact ih ok.2 hr

theorem AllPlans.append {disk : DiskTest} {l r : List (ℕ × ℕ)}
    (hl : AllPlans disk l) (hr : AllPlans disk r) : AllPlans disk (l ++ r) := by
  induction l with
  | nil => exact hr
  | cons i l ih =>
    obtain ⟨a,b⟩ := i
    rw [AllPlans] at hl
    rw [List.cons_append,AllPlans]
    exact ⟨hl.1,ih hl.2⟩

theorem finite_of_rank_list {disk : DiskTest} (hd : DiskSound disk)
    {l : List (ℕ × ℕ)} (he : finiteRanks = l) (ok : AllPlans disk l) :
    ∀ m k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
      d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖ := by
  apply finite_of_plans hd
  intro m k h
  exact ok.apply (he ▸ h)

end Borcea.Far
