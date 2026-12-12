import Borcea.FarNearCheck

/-! In rank one, the slope and intercept are constant. -/

open Polynomial
namespace Borcea.Far.FiniteSplit

def linearCandidate : Candidate := fun h _ _ S => 1-S/((h:ℚ)+2)
def linearDisk : DiskTest := fun h k _ S L => decide (k=1 ∧ L=1-S/((h:ℚ)+2))

theorem linearDisk_sound : DiskSound linearDisk := by
  intro h k R S L ok
  rw [linearDisk,decide_eq_true_eq] at ok
  obtain ⟨rfl,rfl⟩ := ok
  have hd : diag h 1 = 1 + C (-1/((h:ℂ)+2))*X := by
    rw [diag, Finset.sum_range_succ,Finset.sum_range_succ]
    rw [show Far.b h 1 1 = -Far.b h 1 0*((1:ℂ)-0)/((h:ℂ)+2+0) by simpa using
      (b_succ h (show 0 < 1 by decide))]
    simp
  have hs : slope h 1 = C (-1/((h:ℂ)+2)) := by simp [slope,hd]
  have hi : intercept h 1 = 1 := by rw [intercept,hd,hs]; ring
  rw [DiskBound,if_neg (by decide : (1:ℕ) ≠ 0),hs,hi]
  constructor
  · intros; simp
  · intro z _
    rw [eval_one,eval_C,norm_one,norm_div,norm_neg,norm_one,
      ← show (((h:ℝ)+2:ℝ):ℂ) = (h:ℂ)+2 by push_cast; rfl,Complex.norm_of_nonneg (by positivity)]
    push_cast
    exact le_of_eq (by ring)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem one_first : Box.check_rank linearDisk linearCandidate 6 1 5 5 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem one_second : Box.check_rank linearDisk linearCandidate 7 1 6 5 = true := by
  decide +kernel

end Borcea.Far.FiniteSplit
