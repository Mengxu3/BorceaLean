import Borcea.DenseCode

namespace Borcea.Seven.Dense
private theorem lift_run {d : Region} {t : Run} (h : Weighted.runcheck d t = true) :
    runcheck d t = true := by
  induction t generalizing d with
  | «omit» => exact h
  | leaf b e u ts =>
    simp only [Weighted.runcheck,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [runcheck,check,if_pos h.1]
    exact h.2
  | cutA l r ih jh | cutL l r ih jh | cutI l r ih jh =>
    simp only [Weighted.runcheck,runcheck,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,jh h.2⟩

theorem lift {d : Region} (h : Weighted.Solved d) : Solved d := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,lift_run ht⟩
end Borcea.Seven.Dense
