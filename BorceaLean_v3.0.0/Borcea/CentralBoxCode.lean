/-! Common coordinates of the central comparison. All real-valued
coordinates are stored in units of 10⁻¹⁰. M and N are integer degrees. -/
namespace Borcea.Central

def S : Nat := 10000000000

structure Box where
  a : Nat
  b : Nat
  l : Nat
  r : Nat
  M : Nat
  N : Nat
  deriving Repr
end Borcea.Central
