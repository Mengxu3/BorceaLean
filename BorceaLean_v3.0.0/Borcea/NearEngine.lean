/-! Exact integer comparisons for the compact small-radius region. -/
namespace Borcea.Near

def exp_hi (p n : Nat) : Nat :=
  let D := 16000000000
  let X := D+n-p
  1000000000*(6*D^3)^16 / (2*D^3 + 3*X*D^2 + X^3)^16 + 1

end Borcea.Near


/-! All divisions in the exponent round down. Every term of the
integral and the final rescaling round upwards. -/
namespace Borcea.Near

def drop1 (l x y : Nat) :=
  ((400*l*x - 10000*y*y)*1000000000) / 800000000

def drop2 (l x y : Nat) :=
  (25*l*x*(200-y)*1000000000) / (2000000*(5000+9*y))

def drop3 (l t x y : Nat) :=
  (25*(10000-2*t)*x*x*1000000000)/(4000000*(5000+6*y)) +
  (625*l*x*(200-y)*1000000000)/(10000*(5000+9*y)^2)

def decay (p l t x y : Nat) :=
  exp_hi 0 (p * max (drop1 l x y) (max (drop2 l x y) (drop3 l t x y)) / 1000)

def kNum (t k y : Nat) :=
  25000000*(10000*(25000000+81*k*y)+16200*(k+y)*t)

def kDen (k y : Nat) :=
  10000*(25000000-81*k*k)*(25000000-81*y*y)

def distance (k i : Nat) := (2*i+1-2*k)+(2*k-(2*i+1))

def piece (p l t k i : Nat) :=
  (distance k i * decay p l t i (i+1) * kNum t k (i+1)) / kDen k (i+1) + 1

def total (p l t k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total p l t k i + piece p l t k i

def integral (p q l t b k : Nat) := q * total p l t k b / 80000000 + 1

def integral_check (p q l t b k cap : Nat) : Bool :=
  decide (decay p l t b b + integral p q l t b k + cap < 1000000000)

end Borcea.Near

namespace Borcea.Near

structure EndpointLeaf where
  x : Nat
  y : Nat
  G : Nat
  v : Nat
  right : Nat

namespace EndpointLeaf

/-- The three coefficients of the quadratic have denominator 4000000.
The second test clears the square root without natural subtraction. -/
def slope (e : EndpointLeaf) (b : Nat) : Bool :=
  let z := 200 - b
  let s := 228*e.x^2 + 200*z*e.x
  let t := 66*z^2 + 228*e.y^2
  let h := (456*e.x + 200*z)*e.y
  decide (9*(e.x^2+e.y^2) ≤ 10000) &&
  decide (s+t ≤ 8*e.G) && decide (16*e.G*(s+t)+h^2 ≤ 64*e.G^2+4*s*t)

end EndpointLeaf
end Borcea.Near


/-!
The imaginary ratio j ranges over the entire nonnegative real axis.
A finite list gives consecutive closed intervals. The bound 5/2 on
the capped square root allows the last one to extend to infinity.
-/

namespace Borcea.Near

def EndpointLeaf.pos (e : EndpointLeaf) (t : Nat) := e.G + e.x*t
def EndpointLeaf.neg (e : EndpointLeaf) (left : Nat) := e.x*10000 + e.y*left

def EndpointLeaf.weight (e : EndpointLeaf) (p q t left : Nat) :=
  if e.neg left ≤ e.pos t then q else p

def EndpointLeaf.high (e : EndpointLeaf) (p q t left : Nat) :=
  1000000000 + e.weight p q t left * e.pos t

def EndpointLeaf.low (e : EndpointLeaf) (p q t b left : Nat) :=
  1800000*b + e.weight p q t left * e.neg left

def EndpointLeaf.cost (e : EndpointLeaf) (p q t b k cap left : Nat) : Bool :=
  let P := e.high p q t left
  let N := e.low p q t b left
  let h := 5000-9*k
  decide (P ≤ N+3000000000) &&
    decide (b*81*exp_hi P N*(e.v*h + 25*k*10000) ≤ cap*625*200*10000*h)

def endpointCover (p q t b k cap : Nat) : Nat → List EndpointLeaf → Bool
  | _, [] => false
  | left, e :: es =>
    e.slope b && e.cost p q t b k cap left &&
      (decide (25000 ≤ e.v) ||
        (decide (t^2+e.right^2 ≤ e.v^2) && endpointCover p q t b k cap e.right es))

def endpoint_check (p q _l t b k cap : Nat) (a : List EndpointLeaf) :=
  endpointCover p q t b k cap 0 a

end Borcea.Near
