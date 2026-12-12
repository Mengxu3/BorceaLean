import Borcea.SevenRule
import Borcea.SevenRunCover
import Borcea.SevenData

/-! Degree seven. The kernel checks the signed quadrature tests in all
seventeen initial radius intervals. -/
namespace Borcea

theorem Seven.covered {i : ℕ} (hi : i ≤ 16) : Seven.Solved (Seven.start i) := by
  interval_cases i
  · exact Seven.solved0
  · exact Seven.solved1
  · exact Seven.solved2
  · exact Seven.solved3
  · exact Seven.solved4
  · exact Seven.solved5
  · exact Seven.solved6
  · exact Seven.solved7
  · exact Seven.solved8
  · exact Seven.solved9
  · exact Seven.solved10
  · exact Seven.solved11
  · exact Seven.solved12
  · exact Seven.solved13
  · exact Seven.solved14
  · exact Seven.solved15
  · exact Seven.solved16

theorem Seven.impossible (r : Residual 6) : False := by
  obtain ⟨i,hi,hd⟩ := Seven.start_cover r
  obtain ⟨t,ht⟩ := Seven.covered hi
  exact Seven.run_sound (fun h => Seven.Region.contra h) hd (r.primitiveMean_lt (by decide)).le ht

end Borcea
