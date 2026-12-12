import Borcea.PreciseCode

namespace Borcea.Seven.Precise

/-- The intervals for the selected distance have length at most one fifth. -/
def initial (m i : Nat) : Region :=
  ⟨⟨max 1400000000 (2000000000*i),
    min (if m=7 then 35000000000 else 40000000000) (2000000000*(i+1)),
    0,9000000000,m,m⟩,0,9000000000,0⟩
end Borcea.Seven.Precise
