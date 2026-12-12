import Borcea.SevenRunCode
import Borcea.CentralKernelCode
import Mathlib.Data.Nat.Sqrt

/-! A rational direction and a uniform mesh for integration by parts
along the corresponding segment. All rounded outputs have units 10⁻¹⁰. -/
namespace Borcea.Seven.Turn
open Central Affine

structure Dir where
  s : Nat
  c : Nat
  D : Nat
  N : Nat

def dir (id : Nat) : Dir :=
  let k := (id - 1) % 128
  ⟨256*k, 16384-k^2, 16384+k^2, 8*4^((id-1)/128)⟩

namespace Dir
def positive (v : Dir) (d : Region) (e : Row) : Nat :=
  (e.t*(d.M+1)*v.D*S + d.M*e.L*v.D*S + A*v.s*S + (d.M+1)*e.x*d.r*v.s)/(A*v.D)+1

def negative (v : Dir) (d : Region) (e : Row) : Nat :=
  (e.t*d.a*v.D + d.M*2*A*v.D*S + e.u*v.s*S + e.x*(d.M*d.a*v.s+(d.M+1)*d.i*v.c))/(A*v.D)

def allowed (v : Dir) (d : Region) (e : Row) : Bool :=
  decide (e.n ≤ d.M+1 ∧ d.b ≤ e.B*1000 ∧ 5*e.B ≤ 3*e.H ∧ e.y = 0 ∧ e.v = A ∧
    e.z₀*1000*v.D ≤ d.a*v.s ∧ d.b*v.s ≤ e.z₁*1000*v.D ∧
    v.positive d e ≤ v.negative d e + 320000000000)

def epOK (v : Dir) (d : Region) : Ep → Bool
  | none => decide (v.s = 0)
  | some e => v.allowed d e.row

def ep (v : Dir) (d : Region) : Ep → Nat
  | none => S
  | some e =>
    d.b*v.c*expUp (v.positive d e.row) (v.negative d e.row)/(S*v.D)+1

def T (v : Dir) : Nat := v.D*v.N*S

def q (v : Dir) (d : Region) (x : Nat) :=
  v.T^2 + x^2 - 2*x*(v.c*d.l+v.s*d.i)*v.N

def edge (v : Dir) (d : Region) (j : Nat) : Nat :=
  max (v.q d (d.a*v.c*j)) (v.q d (d.b*v.c*j))

def edgeBound (v : Dir) (p k : Nat) : Nat :=
  Nat.sqrt (p^k*S^2 / (v.T^2)^k) + 1

def mesh (v : Dir) (d : Region) : Nat → Nat
  | 0 => 0
  | j+1 => v.mesh d j +
      (2*j+1)*v.edgeBound (max (v.edge d j) (v.edge d (j+1))) (d.M-1)

def endpoint (v : Dir) (d : Region) : Nat := v.edgeBound (v.edge d v.N) d.M

def normCap (d : Region) : Nat := min 9000000000 (hyp d.r d.j)

def check (v : Dir) (d : Region) (e : Ep) : Bool :=
  decide (0 < v.D ∧ 0 < v.N ∧ v.s^2 + v.c^2 = v.D^2) &&
    v.epOK d e &&
    decide (2*(d.M+1)*v.T^2*S*v.endpoint d +
      d.M*(d.M+1)*S*(d.b*v.c)^2*v.mesh d v.N +
      2*d.M*v.T^2*normCap d*v.ep d e < 2*(d.M+1)*v.T^2*S^2)
end Dir
end Borcea.Seven.Turn
