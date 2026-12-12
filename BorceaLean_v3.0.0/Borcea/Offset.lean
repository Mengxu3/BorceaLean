import Borcea.Concentration

/-!
# The offset polynomial in Section 2

The structure records a transformed putative failure. Its construction
from the median normalization appears in OffsetSetup.
-/
open Polynomial
namespace Borcea
noncomputable section

structure Offset (m : ℕ) where
  R : ℝ
  Q : Fin m → ℂ
  ε : Fin m → ℂ
  X : Fin (m+1) → ℂ
  z : ℂ
  A : ℂ
  P : Polynomial ℂ
  lower : 9/10 ≤ R
  upper : R < 1
  Q_ne : ∀ j, Q j ≠ 0
  Q_le : ∀ j, ‖Q j‖ ≤ 1
  Q_norm : ∀ j, ‖Q j‖ = R * ‖1+ε j‖
  centered : ∑ j, ε j = 0
  coeff : A = ∏ j, (1+ε j)
  factors : P = C A * ∏ i, (Polynomial.X - C (X i))
  derivative : P.derivative = C ((m:ℂ)+1) * ∏ j, (Polynomial.X + (Polynomial.X-1)*C (ε j))
  one : P.eval 1 = 0
  costs : (∑ i, ‖X i-z‖) ≤ ((m:ℝ)+1)*R
  center : ‖z‖ ≤ 1
  centroid : (m:ℂ)*(∑ i, X i) = ((m:ℂ)+1)*(∑ j, ε j/(1+ε j))

end
end Borcea
