import Borcea.ExteriorNumeric

/-! Integer coordinates for a certificate, in billionths. -/
namespace Borcea.Exterior

structure NatRange where
  t : ℕ
  T : ℕ
  b : ℕ
  B : ℕ
  L : ℕ
  U : ℕ
  deriving Repr

structure NatGrid where
  h : ℕ
  n : ℕ
  k : ℕ
  deriving Repr

def NatRange.r (d : NatRange) : Range :=
  ⟨(d.t:ℚ)/1000000000,(d.T:ℚ)/1000000000,(d.b:ℚ)/1000000000,
    (d.B:ℚ)/1000000000,(d.L:ℚ)/1000000000,(d.U:ℚ)/1000000000⟩

def NatGrid.g (g : NatGrid) : Grid := ⟨(g.h:ℚ)/1000000000,g.n,g.k⟩

end Borcea.Exterior
