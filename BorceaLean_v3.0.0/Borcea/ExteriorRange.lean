import Borcea.ExteriorParts
import Borcea.ExteriorEndpoint
import Borcea.ExteriorNumeric

/-! Parameters of the exterior comparison and endpoint bounds. -/
namespace Borcea.Exterior
noncomputable section

def shift (a : ℝ) : ℝ := if a ≤ 3 then 3/10 else 0

theorem shift_le {a : ℝ} (ha : 2 ≤ a) : 1 ≤ a-shift a := by
  unfold shift
  split <;> linarith

variable {m : ℕ} (r : Residual m)

def Radial : Prop :=
  ∀ y : ℝ, 1 ≤ y → y ≤ r.a - shift r.a →
    ‖endpointF9 r.a r.w y‖ ≤ Real.exp (-((m:ℝ)/r.a)*
      ((if 1/r.a ≤ 3/10 then 55/100 - 26/100/y else 1/4)*y))

theorem endpoint_all (hm : 29 ≤ m) (ha : 2 ≤ r.a)
    (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (shift r.a:ℂ)‖ ≤
      4/1000*r.a := by
  unfold shift
  split
  next h => exact endpoint_small r hm ha h hmean
  next h =>
    rw [Complex.ofReal_zero]
    linarith only [ha,endpoint_large r hm (lt_of_not_ge h)]

namespace Range

structure Covers (d : Range) (r : Residual m) : Prop where
  t : (d.t:ℝ) ≤ 1/r.a
  T : 1/r.a ≤ (d.T:ℝ)
  b : (d.b:ℝ) ≤ r.a*(primitiveMean r.a r.w).re
  B : r.a*(primitiveMean r.a r.w).re ≤ (d.B:ℝ)
  L : (d.L:ℝ) ≤ (m:ℝ)/r.a
  U : (m:ℝ)/r.a ≤ (d.U:ℝ)

variable {r : Residual m} {d : Range}

theorem Covers.endpoint (hr : d.Covers r) (hm : 29 ≤ m) (ha : 2 ≤ r.a)
    (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (shift r.a:ℂ)‖ ≤
      (d.endpoint:ℝ)*r.a := by
  unfold Range.endpoint
  split
  next ht =>
    have ht' : (d.T:ℝ) ≤ 3/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr ht
    have hu := (div_le_iff₀ r.pos).mp (hr.T.trans ht')
    have ha' : 3 < r.a := by linarith
    rw [shift,if_neg (not_le.mpr ha'),Complex.ofReal_zero]
    push_cast
    exact endpoint_large r hm ha'
  next =>
    push_cast
    exact endpoint_all r hm ha hmean

theorem Covers.tpos (hr : d.Covers r) : 0 < (d.T:ℝ) :=
  lt_of_lt_of_le (one_div_pos.mpr r.pos) hr.T

theorem Covers.upos (hr : d.Covers r) : 0 < (d.U:ℝ) :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast r.positive_degree) r.pos) hr.U

end Range
end
end Borcea.Exterior
