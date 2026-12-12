import Borcea.Reduced
import Borcea.FarNearCheck

/-! The complete finite comparison is a closed Boolean calculation
once a sound disk test and numerical proposals have been supplied. -/
namespace Borcea.Far
open FiniteSplit

def checkRanks (disk : DiskTest) (candidate : Candidate) (depth : ℕ) :=
  finiteRanks.all (fun p => Box.check_rank disk candidate p.1 p.2 (p.1-p.2) depth)

/-- A candidate is arbitrary data. Only the checker needs a soundness proof. -/
theorem checkRanks_sound {disk : DiskTest} {candidate : Candidate} {depth : ℕ}
    (sound : DiskSound disk) (ok : checkRanks disk candidate depth = true) : FiniteCheck := by
  intro m k h hr d hlo hhi
  have he := List.all_eq_true.mp ok (m,k) hr
  have hh : m-k = h := by have := d.size; omega
  change Box.check_rank disk candidate m k (m-k) depth = true at he
  rw [hh] at he
  exact (d.checked_rank hlo hhi sound he).sound

/-- The depths, tests and proposals may instead be chosen independently
on each of the admissible ranks. -/
theorem checkRanks_independent
    (ok : ∀ m k, (m,k) ∈ finiteRanks →
      ∃ (disk : DiskTest) (candidate : Candidate) (depth : ℕ),
        DiskSound disk ∧ Box.check_rank disk candidate m k (m-k) depth = true) : FiniteCheck := by
  intro m k h hr d hlo hhi
  obtain ⟨disk,candidate,depth,hs,he⟩ := ok m k hr
  have hh : m-k = h := by have := d.size; omega
  rw [hh] at he
  exact (d.checked_rank hlo hhi hs he).sound

end Borcea.Far
