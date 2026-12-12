import Borcea.ExteriorNat

/-! Fixed-scale input with exact natural-number fractions at the mesh points. -/
namespace Borcea.Exterior
namespace Fast

def S : ℕ := 1000000000

structure F where
  p : ℕ
  q : ℕ

def F.plus (v w : F) : F := ⟨v.p*w.q + w.p*v.q, v.q*w.q⟩
def F.scale (v : F) (n d : ℕ) : F := ⟨v.p*n,v.q*d⟩
def F.le (v w : F) : Bool := decide (v.p*w.q ≤ w.p*v.q)
def F.down (v : F) (l : ℕ) : ℕ := l*v.p/v.q

def F.correct (g v w : F) (b B L : ℕ) : ℕ :=
  let a := if v.le w then B else b
  let k := g.q*a
  let h := v.q*w.q*S
  L*(g.p*h+k*(v.p*w.q)-k*(w.p*v.q))/(g.q*h)

/-- Eight terms, with denominator 45045. -/
def odd8 (x y : ℕ) : ℕ :=
  45045*x*y^14 + 15015*x^3*y^12 + 9009*x^5*y^10 + 6435*x^7*y^8 +
  5005*x^9*y^6 + 4095*x^11*y^4 + 3465*x^13*y^2 + 3003*x^15

def bloF (i n t : ℕ) : F :=
  let x := i*(S+t)
  let y := 2*S*n + i*(S-t)
  ⟨2*S*odd8 x y,45045*y^15*(S+t)⟩

def bhiF (i n t : ℕ) : F :=
  let x := i*(S+t)
  let y := 2*S*n + i*(S-t)
  let h := 17*(y^2-x^2)
  ⟨2*S*(odd8 x y*h+45045*x^17),45045*y^15*(S+t)*h⟩

def splitF (i j n t : ℕ) : F :=
  F.plus ⟨3*i^2*S,24*S*n^2+8*(S-t)*j*n-3*t*i^2⟩
    ⟨27*i^2*S,72*S*n^2+56*(S-t)*j*n-45*t*i^2⟩

def tailF (i n T : ℕ) : F :=
  if n ≤ i then if 10*T ≤ 3*S then ⟨55*i-26*n,100*n⟩ else ⟨i,4*n⟩ else ⟨0,1⟩

def uF (i j n T : ℕ) : F := ⟨i*(S*n-T*j),S*(n+j)^2⟩
def vF (j n T : ℕ) : F := (bhiF j n T).scale T S
def wF (j n T : ℕ) : F := ⟨T*j,S*(n+j)⟩
def midF (i j n T b : ℕ) : F := ⟨b*i*(S*n-T*j),S^2*n*(n+j)⟩

end Fast
open Fast

def NatRange.arg (d : NatRange) (n i j : ℕ) : ℕ :=
  let a := (tailF i n d.T).down d.L
  if n*S ≤ j*d.T then a else
    let b := max a ((midF i j n d.T d.b).down d.L)
    let u := uF i j n d.T
    let v := vF j n d.T
    let w := wF j n d.T
    if v.le ((u.scale 2 1).plus w) then
      let g := splitF i j n d.t
      let x := g.correct ((bloF i n d.t).scale 2 1) ⟨j*S,S*n-d.T*j⟩ d.b d.B d.L
      let y := g.correct (u.plus w) v d.b d.B d.L
      max b (min x y)
    else b

def NatRange.Exp (d : NatRange) (n i : ℕ) : ℕ :=
  Near.exp_hi 0 (d.arg n i (i+1))

end Borcea.Exterior
