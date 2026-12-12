import Borcea.ExteriorFastRoot

namespace Borcea.Exterior

theorem fastRoot_eq (n : ℕ) : fastRoot n = Nat.sqrt n := by
  unfold fastRoot
  dsimp only
  split
  · exact Nat.eq_sqrt'.mpr ‹_›
  · rfl
end Borcea.Exterior
