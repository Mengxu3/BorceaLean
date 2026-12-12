import Init

/-!
# A two-variable quartic certificate

The first variable is the geometric mean of the scaled reciprocal
radii of the extreme rays. The second is the middle reciprocal radius.
A single integer inequality tests each rectangle, with alternatives
for the product bound and the lower bound on the angular span.
-/

namespace Borcea.Small.QuarticBisect

def N : Int := 2048

def cell (a b c d : Int) : Bool :=
  let p := 6*b^2*d^2
  let q := 6*b^4
  let z := max (max (N^4) p) q
  let A := 2*a*(z-p)+c*(z-q)
  let R := 57*N^2*z-17*N^6-640*c^2*a^4
  let D := 4*d^2*N^2-b^2*(4*d-N)^2
  decide (N^3 < 4*c*a^2 ∨ 47^2*(4*d^2*N^2) < 50^2*D ∨ (2*d*R)^2 < (40*A)^2*D)

def verify : Nat → Int → Int → Int → Bool
  | 0, a, c, t => cell a (a+t) c (c+t)
  | k+1, a, c, t =>
    let s := t/2
    cell a (a+t) c (c+t) ||
      (verify k a c s && verify k a (c+s) (t-s) &&
       verify k (a+s) c (t-s) && verify k (a+s) (c+s) (t-s))


theorem both (k : Nat) (a c t : Int)
    (ll : verify k a c (t/2) = true)
    (lr : verify k a (c+t/2) (t-t/2) = true)
    (rl : verify k (a+t/2) c (t-t/2) = true)
    (rr : verify k (a+t/2) (c+t/2) (t-t/2) = true) :
    verify (k+1) a c t = true := by
  rw [verify, ll,lr,rl,rr]
  exact Bool.or_true _

end Borcea.Small.QuarticBisect
