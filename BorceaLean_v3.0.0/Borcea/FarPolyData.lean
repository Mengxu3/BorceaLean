import Borcea.FarPoly

/-!
# Finite calculation for the normalized diagonal

Write m=80+y and w=a+i b. Use integer polynomial arithmetic in
a, y, t=b². Complex pairs (u,v) stand for u+i b v. The third
component of the recurrence tracks the last summand.
-/
namespace Borcea.Far.Check

abbrev Poly := List (List (List ℤ))
abbrev Pair := Poly × Poly

def realPart : Poly := [[], [[1]]]
def excess : Poly := [[[], [1]]]
def imagSq : Poly := [[[0,1]]]

def pairAdd (p q : Pair) : Pair := (add p.1 q.1, add p.2 q.2)
def scaled (c : Poly) (p : Pair) : Pair := (mul c p.1, mul c p.2)
def step (s : ℤ) (c : Poly) (p : Pair) : Pair :=
  scaled c (add (mul (add realPart (lit s)) p.1) (mul (lit (-1)) (mul imagSq p.2)),
    add p.1 (mul (add realPart (lit s)) p.2))

def sq (p : Pair) : Poly := add (mul p.1 p.1) (mul imagSq (mul p.2 p.2))

def num (k : ℕ) : ℤ := if k = 1 then 83 else 77+4*(k:ℤ)
def den (k : ℕ) : ℤ := if k = 1 then 120 else 80*(k:ℤ)
def D (k j : ℕ) : Poly :=
  mul (lit (den k)) (add (lit (82-(k:ℤ)+j)) excess)
def N (k j : ℕ) : Poly :=
  mul (lit (num k * ((k:ℤ)-j))) (add (lit 80) excess)

def run (k : ℕ) : ℕ → Pair × Pair × Pair
  | 0 => let u : Pair := (lit 1, []); (u,u,u)
  | j+1 =>
    let p := run k j
    let t := step (-1) (N k j) p.2.2
    (pairAdd (step 1 (D k j) p.1) t,step 1 (D k j) p.2.1,t)

def diff (k : ℕ) : Poly :=
  let p := run k k
  add (mul (lit 10000) (sq p.1)) (mul (lit (-729)) (sq p.2.1))

def verified (k : ℕ) : Bool :=
  (diff k).all (fun p => p.all (check 6))

end Borcea.Far.Check
