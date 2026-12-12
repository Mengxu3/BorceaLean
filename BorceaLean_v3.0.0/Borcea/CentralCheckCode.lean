import Borcea.CentralPrefixCode
import Borcea.CentralTailCode
import Borcea.CentralEndpointCode
import Borcea.CentralCoverCode

/-! Computations for one box in the central interval. Bands cover the
possible absolute imaginary parts of the mean. In each band we choose
the shift and both meshes independently. -/
namespace Borcea.Central

structure Band where
  J : Nat
  h : Nat
  c : Nat
  endpoint : Ep
  boundary : Rule
  first : List Step
  last : List Step

inductive Witness where
  | tilt (e : Ep)
  | bands (bs : List Band)

namespace Box

def bandOK (d : Box) (j : Nat) (u : Band) : Bool :=
  decide (u.c + u.endpoint.z ≤ d.a ∧ u.c ≤ 8000000000 ∧ u.h ≤ 2000000000) &&
    d.epOK u.endpoint j &&
    d.prefixOK u.c u.boundary u.first && d.tailOK u.c u.endpoint.z u.last &&
    decide (d.prefixCost u.c u.h u.boundary u.first*S +
      d.D u.h u.h j u.J*(d.tailCost u.c u.last + d.ep u.endpoint j) < S*S)

def bandsOK (d : Box) (j : Nat) : List Band → Bool
  | [] => false
  | u::us => d.bandOK j u && (decide (d.imax ≤ u.J) || d.bandsOK u.J us)

def test (d : Box) : Witness → Bool
  | .tilt e => d.tilt e
  | .bands bs => d.bandsOK 0 bs

end Box
end Borcea.Central
