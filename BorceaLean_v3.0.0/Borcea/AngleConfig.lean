import Borcea.AngleMeanCap
import Borcea.Remaining

/-! # Reflected reciprocal coordinates in degrees four through six

After reflection in the selected zero, x and y are the reciprocals
of the remaining zeros and of the critical points, respectively.
-/
namespace Borcea.Small.Angle

structure Config (m : ℕ) where
  a : ℝ
  x : Fin m → ℂ
  y : Fin m → ℂ
  degree : 3 ≤ m ∧ m ≤ 5
  pos : 0 < a
  outer : 2*a ≤ (m:ℝ)+3
  x_le : ∀ i, ‖x i‖ ≤ 1
  y_le : ∀ i, ‖y i‖ ≤ 1
  x_ge : ∀ i, 1/((m:ℝ)+1) ≤ ‖x i‖
  y_ge : ∀ i, 1/((m:ℝ)+1) ≤ ‖y i‖
  budget : ∑ i, ‖(x i)⁻¹-(a:ℂ)‖ = (m:ℝ)+1-a
  sum_norm : ∑ i, ‖(y i)⁻¹-(a:ℂ)‖ ≤ (m:ℝ)
  low : (∑ i,x i).re ≤ (meanCap m : ℝ)/1000000000*(m:ℝ)
  first : (∑ i,y i) = 2*∑ i,x i
  centroid : ((m:ℂ)+1)*(∑ i,(y i)⁻¹) = (m:ℂ)*∑ i,(x i)⁻¹
  log : (∑ i,Real.log ‖y i‖)-(∑ i,Real.log ‖x i‖) = Real.log ((m:ℝ)+1)
  identity : ∀ z : ℂ, ‖z‖ < 1 → (∏ i, (1-z*y i)) =
    (1-z*∑ i,x i/(1-z*x i))*(∏ i, (1-z*x i))

end Borcea.Small.Angle
