import Borcea.CentralBoxCode

namespace Borcea.Seven

/-- A real box for the selected radius, real part of the mean, and absolute
imaginary part. The last coordinate is a chosen direction of projection. -/
structure Region extends Central.Box where
  i : Nat
  j : Nat
  β : Nat
  deriving Repr

end Borcea.Seven
