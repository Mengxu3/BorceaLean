import Borcea.ExteriorFast

/-! Kernel replay of a proposed sequence of exterior subdivisions. -/
namespace Borcea.Exterior

inductive Axis where
  | t | b | l

inductive Plan where
  | leaf (g : NatGrid)
  | empty
  | split (a : Axis) (l r : Plan)

namespace NatRange

def trim (d : NatRange) : NatRange := { d with L := max d.L (29*d.t) }

def left (d : NatRange) : Axis → NatRange
  | .t => { d.trim with T := (d.t+d.T)/2 }
  | .b => { d.trim with B := (d.b+d.B)/2 }
  | .l => { d.trim with U := (d.trim.L+d.U)/2 }

def right (d : NatRange) : Axis → NatRange
  | .t => { d.trim with t := (d.t+d.T)/2 }
  | .b => { d.trim with b := (d.b+d.B)/2 }
  | .l => { d.trim with L := (d.trim.L+d.U)/2 }

def run (d : NatRange) : Plan → Bool
  | .empty => decide (d.U < d.trim.L)
  | .leaf g => d.trim.test g
  | .split a l r => (d.left a).run l && (d.right a).run r

def Accepted (d : NatRange) : Prop := ∃ p, d.run p = true

theorem Accepted.split {d : NatRange} (a : Axis)
    (hl : (d.left a).Accepted) (hr : (d.right a).Accepted) : d.Accepted := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.split a l r,by rw [run,hl,hr]; rfl⟩

def start (i j : ℕ) : NatRange :=
  ⟨i,j,0,2000000000,6000000000,625000000000⟩

end NatRange
end Borcea.Exterior
