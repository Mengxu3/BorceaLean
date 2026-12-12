import Borcea.SevenSampleCode
import Borcea.SevenNodeCode
import Borcea.SevenCoeffCode

/-! # Signed moment certificates for the primitive integral

The weights are completely free. The test subtracts their moments from
the moments of integration. Each residual moment is then paired with
the appropriate coefficient bound. -/
namespace Borcea.Seven
open Central

structure Bal where
  p : Nat
  n : Nat

def Bal.plus (x y : Bal) : Bal := ⟨x.p+y.p,x.n+y.n⟩
def Bal.mul (x : Bal) (k : Nat) : Bal := ⟨x.p*k,x.n*k⟩

/-- Lower bound on (p−n)/D times a quantity enclosed between
(L−O)/S and (H−O)/S. -/
def Bal.pay (x : Bal) (D L H O : Nat) : Bal :=
  let a := x.p-x.n
  let b := x.n-x.p
  ⟨(a*L+b*O)/D, (b*H+a*O)/D+1⟩

structure Sample where
  x : Node
  w : Bal

def Sample.pay (d : Region) (t : Sample) : Bal :=
  let M := t.x.M d
  t.w.pay S (d.loNode t.x.j M) (M+S) S

def samples (d : Region) : List Sample → Bal
  | [] => ⟨0,0⟩
  | t :: ts => (t.pay d).plus (samples d ts)

def moments (k : Nat) : List Sample → Bal
  | [] => ⟨0,0⟩
  | t :: ts => (t.w.mul (t.x.X^k)).plus (moments k ts)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def binom (m k : Nat) := factorial m/(factorial k * factorial (m-k))

def resid (s k : Nat) (ts : List Sample) : Bal :=
  let u := (moments k ts).mul (k+1)
  ⟨s^(k+1)+u.n, u.p⟩

def coefPay (d : Region) (s k : Nat) (ts : List Sample) : Bal :=
  let R := resid s k ts
  let D := (k+1)*S^(k+1)
  if k ≤ 2 then R.pay D (d.lo k) (d.hi k) (1000*S)
  else
    let h := binom d.M k*S
    R.pay D 0 (2*h) h

def charges (d : Region) (s : Nat) (ts : List Sample) : Nat → Bal
  | 0 => ⟨0,0⟩
  | k+1 => (charges d s ts k).plus (coefPay d s k ts)

def total (d : Region) (s : Nat) (ts : List Sample) : Bal :=
  (samples d ts).plus (charges d s ts (d.M+1))

def Region.check (d : Region) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  let s := d.a-e.z
  let w := total d s ts
  d.toBox.epOK e d.i && decide (e.z ≤ d.a) && decide (u.X ≤ d.a) &&
    ts.all (fun t => decide (t.x.X ≤ d.a)) &&
    decide (d.toBox.ep e d.i+(d.M+1)*(w.n+d.loss s u) < (d.M+1)*w.p)

end Borcea.Seven
