import Borcea.FarNearBox

/-! The rational box formulas have the same values in the real field. -/

namespace Borcea.Far

variable (m k h : ℕ) (lo A B t v x W r δ : ℚ)

@[simp] theorem cast_boxD :
    ((boxD m k A v x : ℚ) : ℝ) = boxD m k (A:ℝ) v x := by
  unfold boxD
  simp

@[simp] theorem cast_boxE :
    ((boxE m k lo A t v x : ℚ) : ℝ) = boxE m k (lo:ℝ) A t v x := by
  unfold boxE
  by_cases hh : lo < t <;> simp [hh]

@[simp] theorem cast_boxH :
    ((boxH m k lo A t x : ℚ) : ℝ) = boxH m k (lo:ℝ) A t x := by
  unfold boxH
  by_cases hh : lo < t <;> simp [hh]

@[simp] theorem cast_boxW :
    ((boxW m k lo A t v x : ℚ) : ℝ) = boxW m k (lo:ℝ) A t v x := by
  unfold boxW
  simp

@[simp] theorem cast_boxR :
    ((boxR m k A B v x δ : ℚ) : ℝ) = boxR m k (A:ℝ) B v x δ := by
  unfold boxR
  simp

@[simp] theorem cast_boxS :
    ((boxS m k lo A B t v x δ : ℚ) : ℝ) = boxS m k (lo:ℝ) A B t v x δ := by
  unfold boxS
  simp

@[simp] theorem cast_boxC :
    ((boxC m k h W r δ : ℚ) : ℝ) = boxC m k h (W:ℝ) r δ := by
  unfold boxC
  simp

end Borcea.Far
