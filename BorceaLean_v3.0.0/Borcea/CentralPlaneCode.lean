import Init

/-! A reference radius and node in hundredths, with U,C,V in
hundred-millionths. -/
namespace Borcea.Central
structure Plane where
  A : Nat
  Y : Nat
  u : Int
  c : Int
  v : Nat
  deriving Repr, DecidableEq
end Borcea.Central
