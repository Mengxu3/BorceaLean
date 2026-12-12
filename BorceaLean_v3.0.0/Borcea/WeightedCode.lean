import Borcea.PreciseCode
import Borcea.WeightedNodeCode

/-! Signed quadrature with two logarithmic disks. -/
namespace Borcea.Seven.Weighted
open Central

def pay (d : Region) (t : Sample) : Bal :=
  let M := t.x.M d
  t.w.pay S (loNode d t.x.j M) (M+S) S

def samples (d : Region) : List Sample → Bal
  | [] => ⟨0,0⟩
  | t :: ts => (pay d t).plus (samples d ts)

def total (d : Region) (s : Nat) (ts : List Sample) : Bal :=
  (samples d ts).plus (Precise.charges d s ts (d.M+1))

def check (d : Region) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  let s := d.a-e.z
  let w := total d s ts
  d.toBox.epOK e d.i && decide (e.z ≤ d.a) && decide (u.X ≤ d.a) &&
    ts.all (fun t => decide (t.x.X ≤ d.a)) &&
    decide (Precise.stretch*d.toBox.ep e d.i+(d.M+1)*(w.n+Precise.stretch*d.loss s u) < (d.M+1)*w.p)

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
  | .leaf β e u ts => decide (β ≤ 15000000000) && check {d with β := β} e u ts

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

end Borcea.Seven.Weighted
