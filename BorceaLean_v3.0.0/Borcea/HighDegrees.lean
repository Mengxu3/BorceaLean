import Borcea.DenseDegree
import Borcea.Move
import Borcea.Checks15
import Borcea.Checks16
import Borcea.Checks17
import Borcea.Checks18
import Borcea.Checks19
import Borcea.Checks20
import Borcea.Checks21
import Borcea.Checks22
import Borcea.Checks23
import Borcea.Checks24
import Borcea.Checks25
import Borcea.Checks26
import Borcea.Checks27
import Borcea.Checks28
import Borcea.Checks29
import Borcea.Checks30

namespace Borcea
open Seven

theorem degree_sixteen_through_31 {m : ℕ} (hl : 15 ≤ m) (hu : m ≤ 30) : Residual m → False := by
  intro r
  obtain ⟨i,hi,hj,hd⟩ := Weighted.high_cover r hl hu
  have h : Dense.Solved (Weighted.highStart m i) ∨ Move.Solved (Weighted.highStart m i) := by
    interval_cases m
    · exact Dense.checked15 hi hj
    · exact Dense.checked16 hi hj
    · exact Dense.checked17 hi hj
    · exact Dense.checked18 hi hj
    · exact Dense.checked19 hi hj
    · exact Dense.checked20 hi hj
    · exact Dense.checked21 hi hj
    · exact Dense.checked22 hi hj
    · exact Dense.checked23 hi hj
    · exact Dense.checked24 hi hj
    · exact Dense.checked25 hi hj
    · exact Dense.checked26 hi hj
    · exact Dense.checked27 hi hj
    · exact Dense.checked28 hi hj
    · exact Dense.checked29 hi hj
    · exact Dense.checked30 hi hj
  have hn := (r.primitiveMean_lt (by omega)).le
  rcases h with h|h
  · exact h.excludes hd hn
  · exact h.excludes hd hn

end Borcea
