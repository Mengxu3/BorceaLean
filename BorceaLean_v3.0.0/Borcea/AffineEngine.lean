import Init

/-! # Natural number verification of the endpoint supports

Each radial interval has a single logarithm tangent for the whole
circle of directions. No angular sampling is needed.
-/

namespace Borcea.Affine

def A : Nat := 10000000
def M : Nat := 16777216
def D : Nat := 1677721600000000000000

/-- The upper end of a closed interval and the tangent value are
dyadics with denominator M. The last five bits give the normalization
of the positive numerator of the tangent value. -/
def right (c : Nat) := c / 34359738368
def num (c : Nat) := c / 32 % 1073741824
def bin (c : Nat) := c % 32

/-- An upper bound on log(T)+20 in units of one hundred-millionth. -/
def logUp (p k : Nat) : Nat :=
  let a := p - 2^k
  let b := p + 2^k
  let P := 840*a*b^8 + 280*a^3*b^6 + 168*a^5*b^4 + 120*a^7*b^2 + 105*a^9
  336446768 + k*69314719 + (P*100000000)/(420*b^9) + 1

/-- Scaled by D. The stored intercept is L+2, and the two stored
direction coefficients are u+1 and v+1. -/
structure Slope where
  z : Nat
  t : Nat
  x : Nat
  y : Nat
  L : Nat
  u : Nat
  v : Nat

/-- The first pair represents the signed constant. The remaining
pairs represent the two signed direction coefficients. -/
def cone (p q b c d e : Nat) : Bool :=
  decide (q ≤ p) && decide
    (b*b+c*c+d*d+e*e+2*p*q ≤ p*p+q*q+2*(b*c+d*e))

def Slope.node (s : Slope) (r T U : Nat) : Bool :=
  cone
    (2*T*(s.t*r+s.L*D) + 17*T*D*D)
    (T*U*D+D*(r*r+s.z*s.z))
    (2*(T*s.u*D+s.z*r*D))
    (2*T*(D*D+s.x*r))
    (2*T*s.v*D)
    (2*T*(D*D+s.y*r))

def Slope.cell (s : Slope) (l c : Nat) : Bool :=
  let p := num c
  let k := bin c
  let T := p*100000000000000
  let U := logUp p k * 16777216000000
  decide (2^k ≤ p) && decide (p ≤ 2*2^k) &&
    s.node (l*100000000000000) T U &&
    s.node (right c*100000000000000) T U

def Slope.cover (s : Slope) : Nat → List Nat → Bool
  | _, [] => false
  | l, c :: cs => s.cell l c && (decide (5*M ≤ right c) || s.cover (right c) cs)

def Slope.check (s : Slope) (cells : List Nat) : Bool :=
  decide (5*s.z ≤ 4*D) && decide (D ≤ 4*s.t) &&
    decide (16*(s.x*s.x+s.y*s.y) ≤ (4*s.t-D)^2) && s.cover 0 cells

/-- Parameters in units of a ten-millionth except the integral degree.
The shifts for L, u, v are the same as in Slope. -/
structure Row where
  n : Nat
  B : Nat
  z₀ : Nat
  z₁ : Nat
  t : Nat
  x : Nat
  y : Nat
  L : Nat
  u : Nat
  X : Nat
  H : Nat
  v : Nat

def Row.first (r : Row) (z : Nat) : Slope :=
  let g := 167772160000000
  ⟨z*g, r.t*g, r.x*g, r.y*g, r.L*g, r.u*g, r.v*g⟩

def Row.second (r : Row) (z : Nat) : Slope :=
  let g := 167772160000000
  let h := 83886080000000
  let C := r.X*(3*r.H-2*r.B)-r.x*r.B
  ⟨z*g, (r.t-r.X)*g, r.x*h, r.y*h, r.L*g+C*8388608, r.u*g, r.v*g⟩

def Row.scalar (r : Row) : Bool :=
  let a := r.H-A
  let b := r.H+A
  decide (105*r.n*r.X*b^8 ≤
    2*(r.n-1)*r.H*A^2*(105*b^6+35*a^2*b^4+21*a^4*b^2+15*a^6))

def Row.valid (r : Row) : Bool :=
  decide (2 ≤ r.n) && decide (r.z₀ ≤ r.z₁) &&
  decide (r.X ≤ r.t) && decide (r.x*r.x+r.y*r.y ≤ r.X*r.X) &&
  decide (2*A ≤ r.H) && decide (4*r.B ≤ 3*r.H) && r.scalar

structure Proof where
  first : List Nat
  second : List Nat

def Row.atPoint (r : Row) (z : Nat) (p : Proof) : Bool :=
  (r.first z).check p.first && (r.second z).check p.second

def Row.check (r : Row) (p q : Proof) : Bool :=
  r.valid && r.atPoint r.z₁ q && (decide (r.z₀ = r.z₁) || r.atPoint r.z₀ p)

end Borcea.Affine
