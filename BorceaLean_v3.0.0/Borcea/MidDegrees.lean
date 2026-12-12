import Borcea.DenseDegree
import Borcea.Move
import Borcea.Checks07
import Borcea.Checks08
import Borcea.Checks09
import Borcea.Checks10
import Borcea.Checks11
import Borcea.Checks12
import Borcea.Checks13
import Borcea.Checks14

namespace Borcea
open Seven

theorem degree_eight_through_15 {m : ℕ} (hl : 7 ≤ m) (hu : m ≤ 14) : Residual m → False := by
  intro r
  obtain ⟨i,hi,hd⟩ := Precise.mid_cover r hl hu
  have h : Weighted.Solved (Precise.initial m i) ∨ Move.Solved (Precise.initial m i) := by
    interval_cases m
    · exact Weighted.checked7 hi
    · exact Weighted.checked8 hi
    · exact Weighted.checked9 hi
    · exact Weighted.checked10 hi
    · exact Weighted.checked11 hi
    · exact Weighted.checked12 hi
    · exact Weighted.checked13 hi
    · exact Weighted.checked14 hi
  have hn := (r.primitiveMean_lt (by omega)).le
  rcases h with h|h
  · exact (Dense.lift h).excludes hd hn
  · exact h.excludes hd hn

end Borcea
