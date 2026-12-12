import Borcea.FarEngine
import Borcea.FarRankCheck
import Borcea.FarNearAll

/-! Kernel proof relating the lightweight arithmetic to the analytic checker. -/
namespace Borcea.DataRank
open FiniteSplit

def restore (b : Box) : Far.FiniteSplit.Box := ⟨b.A,b.B,b.t,b.v,b.x,b.y⟩

def fromInner : FiniteSplit.Tree ℕ → Far.FiniteSplit.Tree ℕ
  | .leaf n => .leaf n
  | .split l r => .split (fromInner l) (fromInner r)

def fromPlan : Plan → Far.FiniteSplit.Plan
  | .leaf q => .leaf (fromInner q)
  | .split l r => .split (fromPlan l) (fromPlan r)

theorem restore_contract (m k : ℕ) (b : Box) :
    (restore b).contract m k = restore (b.contract m k) := by rfl

theorem restore_bisect (b : Box) :
    (restore b).bisect = (restore b.bisect.1,restore b.bisect.2) := by
  simp only [Far.FiniteSplit.Box.bisect,Box.bisect,restore]
  split_ifs <;> rfl

set_option maxHeartbeats 2000000
private theorem add_eq (p q : List ℤ) : Far.Check.add p q = Check.add p q := by
  induction p generalizing q with
  | nil => rw [Check.add,Far.Check.add]
  | cons a p ih =>
    cases q <;> rw [Check.add,Far.Check.add]
    rw [ih]
    rfl

private theorem mul_eq (p q : List ℤ) : Far.Check.mul p q = Check.mul p q := by
  induction p generalizing q with
  | nil => rw [Check.mul,Far.Check.mul]
  | cons a p ih =>
    cases q <;> rw [Check.mul,Far.Check.mul]
    rw [ih,add_eq]
    rfl

private theorem shift_eq (p : List ℤ) : Far.Check.shift p = Check.shift p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Check.shift,Far.Check.shift,ih,add_eq,mul_eq]

private theorem check_eq (n : ℕ) (p : List ℤ) : Far.Check.check n p = Check.check n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Far.Check.check,Check.check,ih,shift_eq]

private theorem run_eq (n : ℕ) (p : List ℤ) : Far.Schur.run n p = Schur.run n p := by
  induction n generalizing p with
  | zero => rcases p with _|⟨a,_|⟨b,p⟩⟩ <;> rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p => rw [Schur.run,Far.Schur.run]; rw [ih]; rfl

private theorem data_eq (p : List ℤ) : Far.Circle.data p = Circle.data p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [Far.Circle.data,Circle.data]
    simp only [ih,Far.Circle.minus,Circle.minus,add_eq,mul_eq]

private theorem alt_eq (p : List ℤ) : Far.Circle.alt p = Circle.alt p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Far.Circle.alt,Circle.alt,ih]; rfl

private theorem cost_eq (d : ℕ) (p q : List ℤ) (n s l : ℤ) :
    Far.Circle.cost d p q n s l = Circle.cost d p q n s l := by
  simp only [Far.Circle.cost,Circle.cost,Far.Circle.diff,Circle.diff,Far.Circle.band,Circle.band,
    Far.Circle.unit,Circle.unit,Far.Circle.minus,Circle.minus,check_eq,shift_eq,alt_eq,
    data_eq,add_eq,mul_eq]

private theorem num_eq (k R j : ℕ) : Far.Rank.numerator k R j = Rank.numerator k R j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Far.Rank.numerator,Rank.numerator,ih]

private theorem den_eq (h n : ℕ) : Far.Rank.denominator h n = Rank.denominator h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [Far.Rank.denominator,Rank.denominator,ih]

private theorem verify_eq (d h k R S L N : ℕ) :
    Far.Rank.verify d h k R S L N = Rank.verify d h k R S L N := by
  simp only [Far.Rank.verify,Rank.verify,Far.Schur.check,Schur.check,run_eq,cost_eq,
    Far.Rank.a,Rank.a,Far.Rank.q,Rank.q,Far.Rank.coeff,Rank.coeff,Far.Rank.scale,Rank.scale,
    num_eq,den_eq]

theorem disk_eq : Far.testDisk 30 = testDisk 30 := by
  funext h k R S L
  simp only [Far.testDisk,testDisk,verify_eq,Far.units,units]

private theorem sum_eq (f : ℕ → ℕ) (n : ℕ) : Far.Fast.sumN f n = Fast.sumN f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Far.Fast.sumN, Fast.sumN, ih]

theorem clip_eq : Far.clippedFastQ = clippedFastQ := by
  funext m k h W ω V
  simp only [Far.clippedFastQ,clippedFastQ,Far.Fast.fastEnd,Fast.fastEnd,
    Far.Fast.total,Fast.total,Far.Fast.intC,Fast.intC,sum_eq]
  rfl

theorem leaf_eq (m k h : ℕ) (b : Box) (δ Δ : ℚ) (n : ℕ) :
    Far.FiniteSplit.Box.replay_leaf (Far.testDisk 30) m k h (restore b) δ Δ n =
      Box.replay_leaf (testDisk 30) m k h b δ Δ n := by
  rw [disk_eq]
  unfold Far.FiniteSplit.Box.replay_leaf Box.replay_leaf
  rw [clip_eq]
  rfl

theorem inside_eq (m k h : ℕ) (b : Box) (q : FiniteSplit.Tree ℕ) (δ Δ : ℚ) :
    Far.FiniteSplit.Box.replay_inside (Far.testDisk 30) m k h (restore b) (fromInner q) δ Δ =
      Box.replay_inside (testDisk 30) m k h b q δ Δ := by
  induction q generalizing δ Δ with
  | leaf n => exact leaf_eq m k h b δ Δ n
  | split l r il ir =>
    rw [fromInner,Far.FiniteSplit.Box.replay_inside,Box.replay_inside,il,ir]

theorem replay_eq (m k h : ℕ) (plan : Plan) (b : Box) :
    Far.FiniteSplit.Box.replay (Far.testDisk 30) m k h (fromPlan plan) (restore b) =
      Box.replay (testDisk 30) m k h plan b := by
  induction plan generalizing b with
  | leaf q =>
    rw [fromPlan,Far.FiniteSplit.Box.replay,Box.replay,restore_contract,inside_eq]
    rfl
  | split l r il ir =>
    rw [fromPlan,Far.FiniteSplit.Box.replay,Box.replay,restore_contract,restore_bisect]
    exact congrArg₂ Bool.and (il _) (ir _)

theorem transport {m k : ℕ} (ho : ∃ p : Plan, Box.check_plan (testDisk 30) m k (m-k) p = true) :
    Far.PlanOK (Far.testDisk 30) m k := by
  obtain ⟨p,hp⟩ := ho
  exact ⟨fromPlan p,(replay_eq m k (m-k) p (Box.initial m k)).trans hp⟩

end Borcea.DataRank
