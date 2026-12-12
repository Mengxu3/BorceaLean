import Borcea.DenseCode

/-! A proposed upper bound for each square root is checked by squaring.
The candidates fit into consecutive forty-bit fields of a natural number.
The proof of soundness is independent of how the candidates are found. -/
namespace Borcea.Seven
open Central
namespace Turn.Dir

def limb (w j : Nat) := Nat.mod (Nat.shiftRight w (Nat.mul 40 j)) 1099511627776

def larger (a b : Nat) : Nat := bif Nat.ble a b then b else a

/-- The quadratic with constant and linear coefficients shared between all panels. -/
def quadratic (T2 K x : Nat) : Nat :=
  Nat.sub (Nat.add T2 (Nat.mul x x)) (Nat.mul K x)

def segment (T2 K A B j : Nat) : Nat :=
  larger (quadratic T2 K (Nat.mul A j)) (quadratic T2 K (Nat.mul B j))

def fastEdge (v : Dir) (d : Region) : Nat → Nat :=
  segment (Nat.mul v.T v.T) (Nat.mul (Nat.mul 2 (v.c*d.l+v.s*d.i)) v.N)
    (d.a*v.c) (d.b*v.c)

def ceilOK (v : Dir) (p k x : Nat) : Bool :=
  Nat.blt (Nat.div (Nat.mul (Nat.pow p k) 100000000000000000000)
    (Nat.pow (Nat.mul v.T v.T) k)) (Nat.pow x 2)

def panelsOK (v : Dir) (d : Region) (w j : Nat) : Bool :=
  let T2 := Nat.mul v.T v.T
  let K := Nat.mul (Nat.mul 2 (v.c*d.l+v.s*d.i)) v.N
  let k := Nat.sub d.M 1
  let U := Nat.pow T2 k
  let ed := segment T2 K (d.a*v.c) (d.b*v.c)
  Nat.rec (motive := fun _ => Bool) true (fun i h =>
    h && Nat.blt (Nat.div (Nat.mul (Nat.pow (larger (ed i) (ed (Nat.succ i))) k)
      100000000000000000000) U) (Nat.pow (limb w (Nat.succ i)) 2)) j

def panels (w j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i h =>
    Nat.add h (Nat.mul (Nat.succ (Nat.mul 2 i)) (limb w (Nat.succ i)))) j

def quick (v : Dir) (d : Region) (e : Ep) (w : Nat) : Bool :=
  decide (0 < v.D ∧ 0 < v.N ∧ v.s^2 + v.c^2 = v.D^2) &&
    v.epOK d e &&
    v.ceilOK (v.fastEdge d v.N) d.M (limb w 0) &&
    v.panelsOK d w v.N &&
    decide (2*(d.M+1)*v.T^2*S*limb w 0 +
      d.M*(d.M+1)*S*(d.b*v.c)^2*panels w v.N +
      2*d.M*v.T^2*normCap d*v.ep d e < 2*(d.M+1)*v.T^2*S^2)

end Turn.Dir

namespace Dense
def checkTurn (d : Region) (β : Nat) (e : Ep) (w : Nat) : Bool :=
  decide (15000000000 < β) && (Turn.dir (β-15000000000)).quick d e w

/-- The auxiliary node is unused by the original turn test. Its ordinary
index carries the square-root candidates on the turn branch. -/
def fastLeaf (d : Region) (β : Nat) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  if β ≤ 15000000000 then Weighted.check {d with β := β} e u ts
  else checkTurn d β e u.j

def fastRuncheck (d : Region) : Run → Bool
  | .cutA l r =>
    let p := (d.a+d.b)/2
    fastRuncheck {d with b := p} l && fastRuncheck {d with a := p} r
  | .cutL l r =>
    let p := (d.l+d.r)/2
    fastRuncheck {d with r := p} l && fastRuncheck {d with l := p} r
  | .cutI l r =>
    let p := (d.i+d.j)/2
    fastRuncheck {d with j := p} l && fastRuncheck {d with i := p} r
  | .omit => skip d
  | .leaf β e u ts => fastLeaf d β e u ts

end Dense
end Borcea.Seven
