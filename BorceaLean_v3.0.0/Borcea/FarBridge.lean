import Borcea.FarConnector
import Borcea.FarFiniteBounds

/-! The integral with a variable separator. -/
open Polynomial MeasureTheory Real
namespace Borcea.Far
noncomputable section
namespace FiniteSplit
variable {m k h : ℕ} (d : FiniteSplit m k h)

def nearPoly := ∏ i, (1-Polynomial.X+Polynomial.X*C (d.y i))
def pathPoly := d.nearPoly * (1-Polynomial.X+Polynomial.X*C d.ξ)^h

theorem path_eval (z : ℂ) :
    d.pathPoly.eval z = (∏ i, (1-z+z*d.y i)) * (1-z+z*d.ξ)^h := by
  simp only [nearPoly,pathPoly,eval_mul,eval_prod,eval_add,eval_sub,eval_one,eval_X,eval_C,eval_pow]

theorem scale_eval (t : ℂ) :
    d.pathPoly.eval (t*(1-d.ξ)⁻¹) = (1-t)^h * ∏ i, (1-t*d.z i) := by
  have hn := norm_pos_iff.mp (d.delta_pos)
  rw [d.path_eval, mul_comm]
  congr 1
  · congr 1
    field_simp
    ring
  · apply Finset.prod_congr rfl
    intro i _
    unfold y z
    field_simp
    ring

def connector (t : ℝ) := d.pathPoly.eval (1+(t:ℂ)*((1-d.ξ)⁻¹-1))*((1-d.ξ)⁻¹-1)

theorem connect :
    d.Zstar-d.Z0 = ((m:ℂ)+1)*(∫ t in (0:ℝ)..1, d.connector t) := by
  have he := triangle d.pathPoly (1-d.ξ)⁻¹
  simp_rw [d.scale_eval, d.path_eval, mul_assoc] at he
  simp only [Zstar,Z0,connector, d.path_eval, mul_assoc, ← mul_sub]
  exact congrArg (((m:ℂ)+1)*·) he

end FiniteSplit
end
end Borcea.Far
