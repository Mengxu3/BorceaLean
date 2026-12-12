import Borcea.FastCharges
import Borcea.FastSamples
import Borcea.FastTurn
import Borcea.SmallRunCode

/-! The three types of signed tree use the same recursive evaluation.
A successful test produces a witness for the original coverage theorem. -/
namespace Borcea.Seven.Fast
open Central

def check (d : Region) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  let s := Nat.sub d.a e.z
  let w := (samples d ts).plus (charges d s ts (Nat.succ d.M))
  d.toBox.epOK e d.i && decide (e.z ≤ d.a) && decide (u.X ≤ d.a) &&
    ts.all (fun t => decide (t.x.X ≤ d.a)) &&
    Nat.blt (Nat.add (Nat.mul Precise.stretch (d.toBox.ep e d.i))
      (Nat.mul (Nat.succ d.M) (Nat.add w.n (Nat.mul Precise.stretch (d.loss s u)))))
      (Nat.mul (Nat.succ d.M) w.p)

theorem check_eq (d : Region) (e : Ep) (u : Node) (ts : List Sample) :
    check d e u ts = Weighted.check d e u ts := by
  unfold check Weighted.check Weighted.total
  simp only [samples_eq,charges_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq]
  rfl

def test (turn : Bool) (d : Region) (b : Nat) (e : Ep) (u : Node) (ts : List Sample) : Bool :=
  bif Nat.ble b 15000000000 then check {d with β := b} e u ts
  else turn && Dense.checkTurn d b e u.j

noncomputable def run (cut : Region → Bool) (turn : Bool) (d : Region) (t : Run) : Bool :=
  Run.rec (motive := fun _ => Region → Bool)
    (fun _ _ l r d => let v := Nat.div (Nat.add d.a d.b) 2
                      l {d with b := v} && r {d with a := v})
    (fun _ _ l r d => let v := Nat.div (Nat.add d.l d.r) 2
                      l {d with r := v} && r {d with l := v})
    (fun _ _ l r d => let v := Nat.div (Nat.add d.i d.j) 2
                      l {d with j := v} && r {d with i := v})
    cut (fun b e u ts d => test turn d b e u ts) t d

theorem passWeighted (d : Region) (t : Run) (h : run Seven.skip false d t = true) :
    Weighted.Solved d := by
  have he : run Seven.skip false d t = Weighted.runcheck d t := by
    clear h
    induction t generalizing d with
    | «omit» => rfl
    | leaf b e u ts =>
      rw [Weighted.runcheck]
      change test _ d b e u ts = _
      unfold test
      by_cases hb : b ≤ 15000000000
      · simp [hb,check_eq,Nat.ble_eq_true_of_le hb]
      · have hn : Nat.ble b 15000000000 = false := by simp [← Bool.not_eq_true,hb]
        simp [hb,hn]
    | cutA u v ih jh | cutL u v ih jh | cutI u v ih jh =>
      rw [Weighted.runcheck,← ih,← jh]
      rfl
  rw [he] at h
  exact ⟨t,h⟩

theorem passSmallRun (d : Region) (t : Run) (h : run SmallRun.skip false d t = true) :
    SmallRun.Solved d := by
  have he : run SmallRun.skip false d t = SmallRun.runcheck d t := by
    clear h
    induction t generalizing d with
    | «omit» => rfl
    | leaf b e u ts =>
      rw [SmallRun.runcheck]
      change test _ d b e u ts = _
      unfold test
      by_cases hb : b ≤ 15000000000
      · simp [hb,check_eq,Nat.ble_eq_true_of_le hb]
      · have hn : Nat.ble b 15000000000 = false := by simp [← Bool.not_eq_true,hb]
        simp [hb,hn]
    | cutA u v ih jh | cutL u v ih jh | cutI u v ih jh =>
      rw [SmallRun.runcheck,← ih,← jh]
      rfl
  rw [he] at h
  exact ⟨t,h⟩

theorem passDense (d : Region) (t : Run) (h : run Seven.skip true d t = true) :
    Dense.Solved d := by
  have he : run Seven.skip true d t = Dense.fastRuncheck d t := by
    clear h
    induction t generalizing d with
    | «omit» => rfl
    | leaf b e u ts =>
      rw [Dense.fastRuncheck,Dense.fastLeaf]
      change test _ d b e u ts = _
      unfold test
      by_cases hb : b ≤ 15000000000
      · simp [hb,check_eq,Nat.ble_eq_true_of_le hb]
      · have hn : Nat.ble b 15000000000 = false := by simp [← Bool.not_eq_true,hb]
        simp [hb,hn]
    | cutA u v ih jh | cutL u v ih jh | cutI u v ih jh =>
      rw [Dense.fastRuncheck,← ih,← jh]
      rfl
  rw [he] at h
  exact Dense.solved_of_fast d t h

end Borcea.Seven.Fast
