import Borcea.Reduced
import Borcea.FarPolyLarge

/-! The complementary-product exclusion in all degrees at least 81. -/
namespace Borcea

theorem Far.diagonal_checked : Far.DiagonalCheck :=
  fun _ _ _ hm he hk _ hz => Far.diag_large hm he hk hz

theorem Residual.radius_large {m : ℕ} (s : Residual m) (hm : 80 ≤ m) :
    s.a < (m:ℝ)/6 :=
  s.radius_of_diagonal hm (fun k h => Far.diagonal_checked m k h hm)

theorem Far.radius_of_finite (hf : Far.FiniteCheck) {m : ℕ} (hm : 6 ≤ m)
    (s : Residual m) : s.a < outerCut m :=
  Far.radius_reduction hf Far.diagonal_checked hm s

end Borcea
