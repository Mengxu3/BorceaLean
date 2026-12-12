import Borcea.TurnDirCode
import Borcea.WeightedCode

namespace Borcea.Seven.Dense
open Central

def check (d : Region) (β : Nat) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  if β ≤ 15000000000 then Weighted.check {d with β := β} e u ts
  else (Turn.dir (β-15000000000)).check d e

def runcheck (d : Region) : Run → Bool
  | .cutA l r =>
    let p := (d.a+d.b)/2
    runcheck {d with b := p} l && runcheck {d with a := p} r
  | .cutL l r =>
    let p := (d.l+d.r)/2
    runcheck {d with r := p} l && runcheck {d with l := p} r
  | .cutI l r =>
    let p := (d.i+d.j)/2
    runcheck {d with j := p} l && runcheck {d with i := p} r
  | .omit => skip d
  | .leaf β e u ts => check d β e u ts

def Solved (d : Region) := ∃ t, runcheck d t = true

theorem runcheck_cutA {d : Region} {l r : Run}
    (hl : runcheck {d with b := (d.a+d.b)/2} l = true)
    (hr : runcheck {d with a := (d.a+d.b)/2} r = true) :
    runcheck d (.cutA l r) = true := by
  rw [runcheck]; exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem runcheck_cutL {d : Region} {l r : Run}
    (hl : runcheck {d with r := (d.l+d.r)/2} l = true)
    (hr : runcheck {d with l := (d.l+d.r)/2} r = true) :
    runcheck d (.cutL l r) = true := by
  rw [runcheck]; exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem runcheck_cutI {d : Region} {l r : Run}
    (hl : runcheck {d with j := (d.i+d.j)/2} l = true)
    (hr : runcheck {d with i := (d.i+d.j)/2} r = true) :
    runcheck d (.cutI l r) = true := by
  rw [runcheck]; exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem Solved.cutA {d : Region} (hl : Solved {d with b := (d.a+d.b)/2})
    (hr : Solved {d with a := (d.a+d.b)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutA l r,runcheck_cutA u v⟩

theorem Solved.cutL {d : Region} (hl : Solved {d with r := (d.l+d.r)/2})
    (hr : Solved {d with l := (d.l+d.r)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutL l r,runcheck_cutL u v⟩

theorem Solved.cutI {d : Region} (hl : Solved {d with j := (d.i+d.j)/2})
    (hr : Solved {d with i := (d.i+d.j)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutI l r,runcheck_cutI u v⟩

end Borcea.Seven.Dense
