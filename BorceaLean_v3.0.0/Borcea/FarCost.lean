import Borcea.FarFiniteTable
import Borcea.FarOrigin

/-! Exact rational origin bound, including the floor in the exponent. -/
namespace Borcea.Far
noncomputable section

def cost (m : ℕ) : ℚ :=
  let a := (cut600 m:ℚ)/600
  (a ^ ⌊(m:ℚ)*(a-2)/(a-1)⌋₊)⁻¹ * ((((m:ℚ)+1)-a)/m)^m

theorem cost_eq (m : ℕ) : (cost m:ℝ) = farM m (outerCut m) := by
  let a := (cut600 m:ℚ)/600
  have ha : (a:ℝ) = outerCut m := by
    unfold a
    push_cast
    rw [cut_eq]
    ring
  have he : ⌊(m:ℚ)*(a-2)/(a-1)⌋₊ = ⌊(m:ℝ)*(outerCut m-2)/(outerCut m-1)⌋₊ := by
    rw [← Int.floor_toNat,← Int.floor_toNat,← Rat.floor_cast (α := ℝ) ((m:ℚ)*(a-2)/(a-1))]
    push_cast
    rw [ha]
  unfold cost farM
  change (↑((a ^ ⌊(m:ℚ)*(a-2)/(a-1)⌋₊)⁻¹ * ((((m:ℚ)+1)-a)/m)^m) : ℝ) = _
  rw [he]
  push_cast
  rw [ha]

end
end Borcea.Far
