import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! Pure arithmetic kernel for replay with minimal imports. The comparison
with the analysis library is proved in FarEngineSound. -/
namespace Borcea.DataRank

namespace Check

class Ops (α : Type) where
  lit : ℤ → α
  plus : α → α → α
  times : α → α → α
  zero : α

export Ops (lit plus times zero)
instance : Ops ℤ := ⟨id, (·+·), (·*·), 0⟩

variable {α : Type} [Ops α]

def add : List α → List α → List α
  | [], y => y
  | x::xs, [] => x::xs
  | x::xs, y::ys => plus x y :: add xs ys

def mul : List α → List α → List α
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => times x y :: add (ys.map (times x)) (mul xs (y::ys))

instance : Ops (List α) := ⟨fun i => [lit i], add, mul, []⟩

def shift : List ℤ → List ℤ
  | [] => []
  | x :: xs => add [x] (mul [1,1] (shift xs))

def check : ℕ → List ℤ → Bool
  | 0, p => p.all (fun i => decide (0 ≤ i))
  | d+1,p => p.all (fun i => decide (0 ≤ i)) ||
    (decide (0 ≤ p.headD 0) && check d (shift p) && check d (shift p.reverse))

end Check

namespace Schur

def mix (a b : ℤ) (f g : List ℤ) := List.zipWith (fun x y => a*x-b*y) f g

def step (a b : ℤ) (p : List ℤ) :=
  mix a b p.dropLast p.reverse.dropLast

def run : ℕ → List ℤ → Bool
  | 0, [a] => decide (a ≠ 0)
  | 0, _ => false
  | _+1, [] => false
  | d+1, a::l =>
    let b := (a::l).getLast (List.cons_ne_nil _ _)
    decide (|b| < |a|) && run d (step a b (a::l))

def check (p : List ℤ) := run (p.length-1) p

end Schur

namespace Circle
open Check
abbrev P := List ℤ

def minus (p q : P) := add p (mul [-1] q)

def data : P → P × P × P
  | [] => ([],[],[])
  | a :: l =>
    let t := data l
    (add [a] t.2.1, minus (mul [0,1] (add [a] (mul [2] t.2.1))) t.1,
      add [a*a] (add (mul [2*a] t.2.1) t.2.2))

def alt : P → P
  | [] => []
  | a :: l => a :: (alt l).map (times (-1))

def unit (d : ℕ) (p : P) : Bool :=
  decide (0 ≤ p.headD 0) && Check.check d (shift p.reverse)

def band (d : ℕ) (p : P) := unit d p && unit d (alt p)

def diff (p q : P) (n s l : ℤ) :=
  minus (minus (mul [n*n] (data p).2.2) (mul [s*s] (data q).2.2)) [l*l]

def cost (d : ℕ) (p q : P) (n s l : ℤ) :=
  let f := diff p q n s l
  band d f && band d (minus (mul f f) (mul [4*s*s*l*l] (data q).2.2))

end Circle

namespace Rank

def numerator (k R : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => numerator k R j * (-(R:ℤ)) * ((k:ℤ)-j)

def denominator (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 128*(h+2)*denominator (h+1) n

def coeff (h k R j : ℕ) : ℤ :=
  numerator k R j * denominator (h+j) (k-j)

def scale (h k R : ℕ) : ℕ := k*R*denominator h k

def a (h k R : ℕ) :=
  (List.range k).map (fun j : ℕ => (R:ℤ)*((k:ℤ)-j)*coeff h k R j)

def q (h k R : ℕ) :=
  (List.range k).map (fun j : ℕ => (128:ℤ)*((j:ℤ)+1)*coeff h k R (j+1))

def verify (d h k R S L N : ℕ) : Bool :=
  Schur.check (a h k R) &&
    Circle.cost d (a h k R) (q h k R) (128*N) (S*N) (128*L*(scale h k R))

end Rank

namespace Fast

def binom (n j : ℕ) : ℕ := n.factorial / (j.factorial * (n-j).factorial)

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

def momentDen (h : ℕ) := h^(h-2) * h.factorial

def intC (h r : ℕ) :=
  h^(h-2-r) * sumN (fun l =>
    binom r l * (h-2)^(r-l) * 2^l * 2 * (h.factorial / (l+2))) (r+1)

def intE (h r : ℕ) :=
  h^(h-2-r) * 2 * (h-2)^r * (h.factorial / ((r+1)*(r+2)))

def row (m k i r : ℕ) :=
  binom k i * (2+i+r).factorial * (m-(2+i+r)).factorial

def scaledPower (n j a b : ℕ) := a^j * b^(n-j)

def total (m k h A B D E : ℕ) (J : ℕ → ℕ → ℕ) : ℕ :=
  sumN (fun r => binom (h-2) r * J h r * scaledPower (h-2) r D E *
    sumN (fun i => row m k i r * scaledPower k i A B) (k+1)) (h-2+1)

def denominator (m k h B E : ℕ) := m.factorial * momentDen h * B^k * E^(h-2)

def fastEnd (m k h : ℕ) (W ω : ℚ) (J : ℕ → ℕ → ℕ) : ℚ :=
  let z := ω/((h:ℚ)-2)
  (total m k h W.num.toNat W.den z.num.toNat z.den J : ℚ) /
    (denominator m k h W.den z.den : ℚ)

end Fast



def clipQ (h : ℕ) (ω Vmax total second : ℚ) :=
  if ω = 0 then 0 else
    let c := total - second
    let A := total - c/h
    let v := if c = 0 then Vmax else min Vmax (A*ω^2/(2*c))
    v*(A-c*v/ω^2)/2





def clippedFastQ (m k h : ℕ) (W ω Vmax : ℚ) :=
  clipQ h ω Vmax (Fast.fastEnd m k h W ω Fast.intC) (Fast.fastEnd m k h W ω Fast.intE)





def separators : ℕ → List ℕ
  | 6  => [240,240,240,155,105]
  | 7  => [250,250,250,168,105]
  | 8  => [300,300,300,220,140]
  | 9  => [300,300,300,232,153]
  | 10 => [300,300,300,244,145]
  | 11 => [300,300,300,256,179,114]
  | 12 => [300,300,300,268,192,125]
  | 13 => [300,300,300,280,205,136]
  | 14 => [300,300,300,292,218,115]
  | 15 => [320,320,320,304,231,158,120]
  | 16 => [320,320,320,316,244,169,128]
  | 17 => [320,320,320,320,257,180,136]
  | 18 => [320,320,320,320,270,191,115]
  | 19 => [340,340,340,340,283,202,120]
  | 20 => [340,340,340,340,296,213,160,112]
  | 21 => [340,340,340,340,309,224,175,112]
  | 22 | 23 => [345,345,345,345,341,247,170,120,102]
  | 24 => [400,400,400,400,357,259,195,125,102]
  | m => if m ≤ 28 then
      let j := m-24
      [400,400,400,400,360,min 280 (259+12*j),195+9*j,125+5*j,102]
    else [375,375,375,375,355,320,260,189,119,102]

def sepEntry (m i : ℕ) := (separators m).getD i 0

def cut600 (m : ℕ) : ℕ :=
  if m ≤ 6 then 2040 else if m ≤ 7 then 2100 else if m ≤ 14 then 2400
  else if m ≤ 18 then 2520 else if m ≤ 21 then 2640 else if m ≤ 23 then 2670
  else if m ≤ 28 then 3060 else 100*m





def cost (m : ℕ) : ℚ :=
  let a := (cut600 m:ℚ)/600
  (a ^ ⌊(m:ℚ)*(a-2)/(a-1)⌋₊)⁻¹ * ((((m:ℚ)+1)-a)/m)^m



section Formulas
variable {α : Type} [Field α] [LinearOrder α]



def boxD (m k : ℕ) (A v x : α) : α :=
  max 1 ((k:α)*A-m+x-(k-1:α)*v)

def boxE (m k : ℕ) (lo A t v x : α) : α :=
  max (max (boxD m k A v x) (A-((m:α)-x)/k)) (if lo < t then t else 1)

def boxH (m k : ℕ) (lo A t x : α) : α :=
  max (max 0 ((k:α)*(A-1)-m+x)) (if lo < t then t-1 else 0)

def boxW (m k : ℕ) (lo A t v x : α) : α :=
  ((m:α)-x-(A/v-1)*boxH m k lo A t x)/k

def boxR (m k : ℕ) (A B v x δ : α) : α :=
  min (B/boxD m k A v x) (((m:α)+1-x+(k-1:α)*v)/k)/δ

def boxS (m k : ℕ) (lo A B t v x δ : α) : α :=
  min (boxR m k A B v x δ) (B/boxE m k lo A t v x/δ)

def boxC (m k h : ℕ) (W r δ : α) : α :=
  ((m:α)+1)*r^(h+1)/(((h:α)+1)*δ)*(max W ((W+r)/δ))^k



end Formulas

namespace FiniteSplit

structure Box where
  A : ℚ
  B : ℚ
  t : ℚ
  v : ℚ
  x : ℚ
  y : ℚ
  deriving Repr

end FiniteSplit

namespace FiniteSplit.Box

def initial (m k : ℕ) : Box where
  A := (cut600 m:ℚ)/600
  B := ((m:ℚ)+3)/2
  t := (sepEntry m (k+1):ℚ)/100
  v := (sepEntry m k:ℚ)/100
  x := if k = 0 then (m:ℚ) else 0
  y := m

def contract (m k : ℕ) (b : Box) : Box where
  A := b.A
  B := if k = 0 then b.B else min b.B (((m:ℚ)-b.x)/k+b.v)
  t := if k = 0 then b.t else max b.t (b.A-((m:ℚ)-b.x)/k)
  v := b.v
  x := b.x
  y := min b.y ((m:ℚ)-k*(b.A-b.v))

def bisect (b : Box) : Box × Box :=
  if max (6*(b.v-b.t)) (b.y-b.x) ≤ 3*(b.B-b.A) then
    ({b with B := (b.A+b.B)/2}, {b with A := (b.A+b.B)/2})
  else if b.y-b.x ≤ 6*(b.v-b.t) then
    ({b with v := (b.t+b.v)/2}, {b with t := (b.t+b.v)/2})
  else ({b with y := (b.x+b.y)/2}, {b with x := (b.x+b.y)/2})

end FiniteSplit.Box

namespace FiniteSplit.Box

def om (b : Box) : ℚ := b.y/b.t

def r (b : Box) (h : ℕ) : ℚ := b.om/h

def sig (b : Box) : ℚ := 1+b.B/b.t

def p (b : Box) : ℕ := ⌊b.om/b.sig⌋₊

def Vmax (b : Box) (h : ℕ) (δ Δ : ℚ) : ℚ :=
  (b.p:ℚ)*b.sig^2+(b.om-b.p*b.sig)^2 - (h:ℚ)*(max 0 (max (δ-1) (1-Δ)))^2

def Qmax (b : Box) : ℚ :=
  max (b.y/b.A) (if b.A ≤ b.y then 1/2+(b.y^2-b.A^2)/(2*b.t^2) else 0)

def deltaLo (b : Box) (h : ℕ) : ℚ := 1-min (b.r h) (b.Qmax/h)

def deltaHi (b : Box) (h : ℕ) : ℚ := 1+b.r h

end FiniteSplit.Box

namespace FiniteSplit.Box

def up128 (x : ℚ) : ℚ := (⌈x*128⌉₊ : ℚ)/128

def up7 (x : ℚ) : ℚ := (⌈x*10000000⌉₊ : ℚ)/10000000

def threshold (m k : ℕ) : ℚ := (sepEntry m (k+1):ℚ)/100

def W (b : Box) (m k : ℕ) : ℚ := boxW m k (threshold m k) b.A b.t b.v b.x

def Wup (b : Box) (m k : ℕ) : ℚ := up7 (b.W m k)

def R (b : Box) (m k : ℕ) (δ : ℚ) : ℚ :=
  if k = 0 then 0 else up128 (boxR m k b.A b.B b.v b.x δ)

def S (b : Box) (m k : ℕ) (δ : ℚ) : ℚ :=
  if k = 0 then 0 else up128 (boxS m k (threshold m k) b.A b.B b.t b.v b.x δ)

def C (b : Box) (m k h : ℕ) (δ : ℚ) : ℚ :=
  boxC m k h (b.W m k) (b.y/b.t/h) δ

end FiniteSplit.Box

namespace FiniteSplit

abbrev DiskTest := ℕ → ℕ → ℚ → ℚ → ℚ → Bool

end FiniteSplit

namespace FiniteSplit

inductive Tree (α : Type) where
  | leaf (value : α)
  | split (left right : Tree α)

abbrev Plan := Tree (Tree ℕ)

end FiniteSplit

namespace FiniteSplit.Box

def leaf_value (n : ℕ) : ℚ := (n:ℚ)/1280000000

def replay_leaf (disk : DiskTest) (m k h : ℕ) (b : Box) (δ Δ : ℚ) (n : ℕ) : Bool :=
  if n = 0 then decide (b.Vmax h δ Δ < 0) else
  let L := leaf_value n
  let F := clippedFastQ m k h (b.Wup m k) b.om (b.Vmax h δ Δ)
  decide (0 < δ) && disk h k (b.R m k δ) (b.S m k δ) L &&
    decide ((cost m + b.C m k h δ + F) * ((h:ℚ)+1) * Δ < ((m:ℚ)+1)*L)

def replay_inside (disk : DiskTest) (m k h : ℕ) (b : Box) : Tree ℕ → ℚ → ℚ → Bool
  | .leaf n, δ, Δ => replay_leaf disk m k h b δ Δ n
  | .split l r, δ, Δ =>
    replay_inside disk m k h b l δ ((δ+Δ)/2) &&
    replay_inside disk m k h b r ((δ+Δ)/2) Δ

def replay (disk : DiskTest) (m k h : ℕ) : Plan → Box → Bool
  | .leaf t, b =>
    let c := b.contract m k
    replay_inside disk m k h c t (c.deltaLo h) (c.deltaHi h)
  | .split l r, b =>
    let c := b.contract m k
    replay disk m k h l c.bisect.1 && replay disk m k h r c.bisect.2

def check_plan (disk : DiskTest) (m k h : ℕ) (plan : Plan) : Bool :=
  replay disk m k h plan (initial m k)

end FiniteSplit.Box

open FiniteSplit



def units (x : ℚ) : ℕ := ⌊x*128⌋₊

def testDisk (d : ℕ) : DiskTest := fun h k R S L =>
  if k = 0 then decide (L ≤ 1) else
    let r := units R
    let s := units S
    let l := L.num.toNat
    decide (0 < r ∧ R = (r:ℚ)/128 ∧ S = (s:ℚ)/128 ∧ L = (l:ℚ)/L.den) &&
    Rank.verify d h k r s l L.den



end Borcea.DataRank
