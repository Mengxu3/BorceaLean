import Borcea.CentralCheckCode

/-! The arithmetic operations in this copy specialize to the natural
number primitives of the kernel. The last lemma verifies the transfer. -/
namespace Borcea.Central
section

local infixl:65 (priority := high) "+" => Nat.add
local infixl:65 (priority := high) "-" => Nat.sub
local infixl:70 (priority := high) "*" => Nat.mul
local infixl:70 (priority := high) "/" => Nat.div
local infixr:80 (priority := high) "^" => Nat.pow

def fast_expPoly (D X : Nat) : Nat :=
  X^7+21*D^2*X^5+70*D^3*X^4+315*D^4*X^3+924*D^5*X^2+1855*D^6*X+1854*D^7

def fast_expUp (p n : Nat) : Nat :=
  let D := 320000000000
  let X := D+n-p
  10000000000*(5040*D^7)^32 / (fast_expPoly D X)^32 + 1

def fast_rateUp (M N g : Nat) : Nat :=
  if 10000000000 ≤ M*g then M*fast_expUp 0 (M*g)
  else if 0 < N ∧ N*g ≤ 10000000000 then N*fast_expUp 0 (N*g)
  else 36800000000000000000/g+1


def fast_rootSteps (n z : Nat) : Nat → Nat
  | 0 => z
  | Nat.succ k =>
    let u := fast_rootSteps n z k
    (u*u+n)/(2*u)+1

def fast_hyp (x y : Nat) := fast_rootSteps (x*x+y*y) (x+y+1) 4

namespace Box

def fast_imax (d : Box) : Nat :=
  let n := min 81000000000000000000 (2*d.r*S*S/d.a+1) - d.l*d.l
  if n = 0 then 0 else fast_rootSteps n S 20

def fast_tlo (d : Box) : Nat := if S ≤ d.a then S*S/d.b else 0

def fast_thi (d : Box) : Nat := if S ≤ d.a then S*S/d.a+1 else 0

def fast_joint (d : Box) : Nat := if S ≤ d.a then d.fast_thi else S

def fast_ka (d : Box) : Nat :=
  if S ≤ d.a then min S (d.b*d.r/S+1+2*d.fast_thi-S) else d.r

def fast_K (d : Box) (h y : Nat) : Nat :=
  S*S*d.fast_joint*(S*S+y*h+(y+h)*d.fast_ka) / ((S*S-h*h)*(S*S-y*y)) + 1

def fast_den (d : Box) (h₀ h : Nat) : Nat := S*S+h₀*h₀-2*d.r*h

def fast_rad (d : Box) (h₀ h j : Nat) : Nat :=
  S*S*h*(S*S-d.l*d.l-j*j)/((S*S-h*h)*d.fast_den h₀ h)+1

def fast_schur (d : Box) (h₀ h j J : Nat) : Nat :=
  let den := d.fast_den h₀ h
  let rad := d.fast_rad h₀ h j
  let re := max ((h-d.l)*S*S/den+1) ((d.r-h₀)*S*S/den+1+rad)
  let im := J*S*S/den+1
  fast_hyp re im + rad

def fast_simple (d : Box) (h J : Nat) : Nat :=
  min 9000000000 (fast_hyp d.r J) + (h*S/(S-h)+1)

def fast_D (d : Box) (h₀ h j J : Nat) : Nat :=
  let u := min (d.fast_simple h J) (d.fast_schur h₀ h j J)
  (S*S-d.fast_tlo*h₀)*u/(S*S)+1 + (d.fast_thi/d.M+1)

end Box

namespace Box
def fast_weight (d : Box) : Nat :=
  if S < d.a then (S^2*(d.a-S) - 2*d.b*d.r*d.a) / (d.b*(d.a-S)) else 0

def fast_moment (d : Box) : Nat :=
  let t := min S (S^2/d.b)
  let p := t^2/S - 2*(Exterior.fastRoot (d.b*d.r)+1)
  if d.b^2+d.b*S ≤ S^2 then S else max (S/4) (max p d.fast_weight)

def fast_variance (d : Box) : Nat :=
  d.fast_moment - (2*d.r*S/d.a+1)

def fast_q (d : Box) (y : Nat) : Nat :=
  let f := d.l*S/y - S/2
  let g := d.l*(d.a-y)*S^2/(d.a*y*(S+y))
  let h := d.fast_variance*3*S/(6*S+4*y) + d.l*(d.a-y)*S^3/(d.a*y*(S+y)^2)
  max f (max g h)
end Box

def Plane.fast_expPos (p : Plane) := (p.v + p.u.natAbs + (-p.c).toNat)*100
def Plane.fast_expNeg (p : Plane) := p.c.toNat*100

namespace Box

def fast_offset (d : Box) (p : Plane) :=
  max (d.b-p.A*100000000) (p.A*100000000-d.a)

def fast_credit (d : Box) (p : Plane) :=
  ((-p.c).toNat*S + (-p.u).toNat*d.l)*100

def fast_debit (d : Box) (p : Plane) :=
  (p.c.toNat*S + p.u.toNat*d.r + p.v*d.fast_offset p)*100

def fast_planeBound (d : Box) (p : Support) (δ : Nat) : Nat :=
  let q := p.p
  if δ = 0 then (d.fast_credit q - d.fast_debit q)/S
  else if q.fast_expPos ≤ q.fast_expNeg + 320000000000 then
    (d.fast_credit q - (d.fast_debit q + δ*fast_expUp q.fast_expPos q.fast_expNeg))/S
  else 0

def fast_ratio (d : Box) (p : Support) (X : Nat) : Nat :=
  let T := p.p.Y*100000000
  d.fast_planeBound p 0*S^2/(T*T)-((T-X)*S/(S-T)+1)

end Box

namespace Box
open Borcea.Affine
def fast_gain (d : Box) (c : Certified) :=
  (c.row.t+c.row.L)*S + c.row.x*d.r

def fast_loss (d : Box) (c : Certified) (j : Nat) :=
  2*A*S+c.row.x*d.a+c.row.y*j

def fast_deg (d : Box) (c : Certified) (j : Nat) :=
  if d.fast_gain c ≤ d.fast_loss c j then d.M else d.N

def fast_plus (d : Box) (c : Certified) (k : Nat) :=
  ((k+1)*d.fast_gain c + c.row.x*d.a + 3*A*S)/A + 1

def fast_minus (d : Box) (c : Certified) (j k : Nat) :=
  ((k+1)*d.fast_loss c j + c.row.t*d.a + (c.row.L+c.row.u)*S)/A

def fast_cap (d : Box) (c : Certified) (j k : Nat) :=
  fast_expUp (d.fast_plus c k) (d.fast_minus c j k)

def fast_fits (d : Box) (c : Certified) (j k : Nat) : Bool :=
  decide (d.fast_plus c k ≤ d.fast_minus c j k+320000000000)

def fast_admissible (d : Box) (c : Certified) : Bool :=
  decide (c.row.n ≤ d.M+1) && decide (d.b ≤ c.row.B*1000)

def fast_epOK (d : Box) (e : Ep) (j : Nat) : Bool :=
  match e with
  | none => true
  | some c => (d.fast_admissible c && decide (c.row.z₀ ≤ c.row.z₁)) &&
      decide (c.row.z₁*1000 ≤ d.a) && d.fast_fits c j (d.fast_deg c j)

def fast_ep (d : Box) (e : Ep) (j : Nat) : Nat :=
  match e with
  | none => S
  | some c => (d.b-c.row.z₁*1000)*d.fast_cap c j (d.fast_deg c j)/S+1

def fast_dropOK (d : Box) (c : Certified) (k : Nat) : Bool :=
  d.fast_fits c 0 k && decide (d.fast_cap c 0 k < (k+1)*S)

def fast_tilt (d : Box) (e : Ep) : Bool :=
  match e with
  | none => false
  | some c => d.fast_admissible c && decide (c.row.z₀*1000 ≤ d.a) &&
      decide (d.b ≤ c.row.z₁*1000) && d.fast_dropOK c d.M && d.fast_dropOK c d.N

end Box

namespace Box
def fast_stepOK (d : Box) (_X Y : Nat) : Rule → Bool
  | .zero => true
  | .radial => decide (0 < Y ∧ Y ≤ d.a)
  | .ratio p => decide (0 < p.p.Y ∧ p.p.Y ≤ 80 ∧ Y ≤ p.p.Y*100000000 ∧ p.p.Y*100000000 ≤ d.a)
  | .shift _ => true

def fast_step (d : Box) (X Y : Nat) : Rule → Nat
  | .zero => 0
  | .radial => d.fast_q Y*X*X/(S*S)
  | .ratio p => d.fast_ratio p X*X*X/(S*S)
  | .shift p => d.fast_planeBound p (max (p.p.Y*100000000-X) (Y-p.p.Y*100000000))

end Box

namespace Box
def fast_trap (X Y h K E : Nat) : Nat :=
  (Y-X)*((X-h+(h-X))+(Y-h+(h-Y)))*K*E/(2*S^3)+1

def fast_prefixStepsOK (d : Box) (c X : Nat) : List Step → Bool
  | [] => X == c
  | ⟨Y, e⟩ :: xs =>
    decide (X ≤ Y ∧ Y ≤ c) && d.fast_stepOK X Y e && d.fast_prefixStepsOK c Y xs

def fast_prefixStepsCost (d : Box) (h X : Nat) : List Step → Nat
  | [] => 0
  | ⟨Y, e⟩ :: xs =>
    fast_trap X Y h (d.fast_K h Y) (fast_rateUp d.M d.N (d.fast_step X Y e)) + d.fast_prefixStepsCost h Y xs

def fast_prefixOK (d : Box) (c : Nat) (endRule : Rule) (steps : List Step) : Bool :=
  d.fast_stepOK c c endRule && d.fast_prefixStepsOK c 0 steps

def fast_boundary (d : Box) (c g : Nat) : Nat :=
  (S*S-d.fast_tlo*c)*fast_expUp 0 (d.M*g)/(S*S)+1

def fast_prefixCost (d : Box) (c h : Nat) (endRule : Rule) (steps : List Step) : Nat :=
  d.fast_boundary c (d.fast_step c c endRule) + d.fast_prefixStepsCost h 0 steps

end Box

namespace Box
def fast_tailOK (d : Box) (c z : Nat) : List Step → Bool
  | [] => decide (d.b - z ≤ c)
  | ⟨Y, e⟩ :: steps =>
    decide (c ≤ Y) && d.fast_stepOK c Y e && d.fast_tailOK Y z steps

def fast_tailCost (d : Box) (c : Nat) : List Step → Nat
  | [] => 0
  | ⟨Y, e⟩ :: steps =>
    (Y-c)*fast_rateUp d.M d.N (d.fast_step c Y e)/S + 1 + d.fast_tailCost Y steps

end Box

namespace Box
def fast_bandOK (d : Box) (j : Nat) (u : Band) : Bool :=
  decide (u.c + u.endpoint.z ≤ d.a ∧ u.c ≤ 8000000000 ∧ u.h ≤ 2000000000) &&
    d.fast_epOK u.endpoint j &&
    d.fast_prefixOK u.c u.boundary u.first && d.fast_tailOK u.c u.endpoint.z u.last &&
    decide (d.fast_prefixCost u.c u.h u.boundary u.first*S +
      d.fast_D u.h u.h j u.J*(d.fast_tailCost u.c u.last + d.fast_ep u.endpoint j) < S*S)

def fast_bandsOK (d : Box) (j : Nat) : List Band → Bool
  | [] => false
  | u::us => d.fast_bandOK j u && (decide (d.fast_imax ≤ u.J) || d.fast_bandsOK u.J us)

def fast_test (d : Box) : Witness → Bool
  | .tilt e => d.fast_tilt e
  | .bands bs => d.fast_bandsOK 0 bs

end Box

end

private theorem prefixOK_eq (d : Box) (c x : Nat) (xs : List Step) :
    d.fast_prefixStepsOK c x xs = d.prefixStepsOK c x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih =>
    cases v
    rw [Box.fast_prefixStepsOK, Box.prefixStepsOK, ih]
    rfl

private theorem prefixCost_eq (d : Box) (h x : Nat) (xs : List Step) :
    d.fast_prefixStepsCost h x xs = d.prefixStepsCost h x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih =>
    cases v
    rw [Box.fast_prefixStepsCost, Box.prefixStepsCost, ih]
    rfl

private theorem tailOK_eq (d : Box) (x z : Nat) (xs : List Step) :
    d.fast_tailOK x z xs = d.tailOK x z xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih =>
    cases v
    rw [Box.fast_tailOK, Box.tailOK, ih]
    rfl

private theorem tailCost_eq (d : Box) (x : Nat) (xs : List Step) :
    d.fast_tailCost x xs = d.tailCost x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih =>
    cases v
    rw [Box.fast_tailCost, Box.tailCost, ih]
    rfl

set_option maxHeartbeats 2000000 in
private theorem band_eq (d : Box) (j : Nat) (u : Band) :
    d.fast_bandOK j u = d.bandOK j u := by
  rw [Box.fast_bandOK,Box.bandOK,Box.fast_prefixOK,Box.prefixOK,
    Box.fast_prefixCost,Box.prefixCost,prefixOK_eq,prefixCost_eq,tailOK_eq,tailCost_eq]
  rfl

private theorem bands_eq (d : Box) (j : Nat) (us : List Band) :
    d.fast_bandsOK j us = d.bandsOK j us := by
  induction us generalizing j with
  | nil => rfl
  | cons u us ih =>
    rw [Box.fast_bandsOK,Box.bandsOK,band_eq,ih]
    rfl

theorem Box.fast_test_eq (d : Box) (w : Witness) : d.fast_test w = d.test w := by
  cases w with
  | tilt => rfl
  | bands bs => exact bands_eq d 0 bs

theorem Box.from_fast {d : Box} (hs : d.Solved Box.fast_test) : d.Solved Box.test := by
  have he : Box.fast_test = Box.test := funext fun d => funext (Box.fast_test_eq d)
  rw [← he]
  exact hs

end Borcea.Central
