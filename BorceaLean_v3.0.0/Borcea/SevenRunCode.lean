import Borcea.SevenRuleCode

/-! Closed bisection certificates for the projected primitive. -/
namespace Borcea.Seven
open Central

inductive Run where
  | cutA (left right : Run)
  | cutL (left right : Run)
  | cutI (left right : Run)
  | «omit»
  | leaf (β : Nat) (e : Ep) (u : Node) (ts : List Sample)

def skip (d : Region) : Bool :=
  let v := d.l^2+d.i^2
  decide (81000000000000000000 < v) || decide (2*d.r*S^2 < d.a*v)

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
  | .leaf β e u ts => decide (β ≤ 15000000000) && ({d with β := β} : Region).check e u ts

def start (i : Nat) : Region :=
  ⟨⟨max 1400000000 (i*2000000000),(i+1)*2000000000,0,9000000000,6,6⟩,0,9000000000,0⟩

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

end Borcea.Seven
