import Borcea.FastMoveCode
import Borcea.KernelTree

/-! The same signed quadrature with the improved endpoint loss. -/
namespace Borcea.Seven.Move
open Central Fast
def check (d : Region) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  let s := Nat.sub d.a e.z
  let w := (Fast.samples d ts).plus (Fast.charges d s ts (Nat.succ d.M))
  d.toBox.epOK e d.i && decide (e.z ≤ d.a) && decide (u.X ≤ d.a) &&
    ts.all (fun t => decide (t.x.X ≤ d.a)) &&
    Nat.blt (Nat.add (Nat.mul Precise.stretch (d.toBox.ep e d.i))
      (Nat.mul (Nat.succ d.M) (Nat.add w.n (Nat.mul Precise.stretch (FastMove.loss d s u)))))
      (Nat.mul (Nat.succ d.M) w.p)

theorem check_eq (d : Region) (e : Ep) (u : Node) (ts : List Sample) :
    check d e u ts = FastMove.check d e u ts := by
  unfold check FastMove.check Weighted.total
  simp only [Fast.samples_eq,Fast.charges_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq]
  rfl

noncomputable def run (d : Region) (t : Run) : Bool :=
  Run.rec (motive := fun _ => Region → Bool)
    (fun _ _ l r d => let v := Nat.div (Nat.add d.a d.b) 2
                      l {d with b := v} && r {d with a := v})
    (fun _ _ l r d => let v := Nat.div (Nat.add d.l d.r) 2
                      l {d with r := v} && r {d with l := v})
    (fun _ _ l r d => let v := Nat.div (Nat.add d.i d.j) 2
                      l {d with j := v} && r {d with i := v})
    Seven.skip (fun b e u ts d => Nat.ble b 15000000000 && check {d with β := b} e u ts) t d

def Solved (d : Region) := ∃ t, run d t = true

theorem Solved.cutA {d : Region} (hl : Solved {d with b := (d.a+d.b)/2})
    (hr : Solved {d with a := (d.a+d.b)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutA l r,Bool.and_eq_true_iff.mpr ⟨u,v⟩⟩

theorem Solved.cutL {d : Region} (hl : Solved {d with r := (d.l+d.r)/2})
    (hr : Solved {d with l := (d.l+d.r)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutL l r,Bool.and_eq_true_iff.mpr ⟨u,v⟩⟩

theorem Solved.cutI {d : Region} (hl : Solved {d with j := (d.i+d.j)/2})
    (hr : Solved {d with i := (d.i+d.j)/2}) : Solved d := by
  obtain ⟨l,u⟩ := hl
  obtain ⟨r,v⟩ := hr
  exact ⟨.cutI l r,Bool.and_eq_true_iff.mpr ⟨u,v⟩⟩

end Borcea.Seven.Move

namespace Borcea.Seven.Fast
theorem passMove (d : Region) (t : Run) (h : Move.run d t = true) : Move.Solved d :=
  ⟨t,h⟩
end Borcea.Seven.Fast
