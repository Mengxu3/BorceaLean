import Borcea.WeightedCode

namespace Borcea.Seven.Weighted

def highCap (m : Nat) : Nat :=
  if m ≤ 18 then 42000000000 else if m ≤ 21 then 44000000000
  else if m ≤ 23 then 44500000000 else if m ≤ 28 then 51000000000 else 50000000000

def highCount (m : Nat) : Nat :=
  if m ≤ 18 then 21 else if m ≤ 21 then 22 else if m ≤ 23 then 23
  else if m ≤ 28 then 26 else 25

/-- Each interval has length at most one fifth. -/
def highStart (m i : Nat) : Region :=
  ⟨⟨max 3600000000 (2000000000*i),
    min (highCap m) (2000000000*(i+1)),0,9000000000,m,m⟩,0,9000000000,0⟩

end Borcea.Seven.Weighted
