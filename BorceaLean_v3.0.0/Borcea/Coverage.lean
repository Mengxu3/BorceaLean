import Borcea.FirstVariance
import Borcea.Concentration
import Borcea.SmallScale
import Borcea.Quadrature
import Borcea.LogDisk

/-! Integral and projection tests in the normalization of the proof. -/
open MeasureTheory
namespace Borcea
noncomputable section

/-- The paper's a₀(n), with the argument changed to m = n-1. -/
def outerCut (m : ℕ) : ℝ :=
  if m ≤ 6 then 17/5 else if m ≤ 7 then 7/2 else if m ≤ 14 then 4
  else if m ≤ 18 then 21/5 else if m ≤ 21 then 22/5 else if m ≤ 23 then 89/20
  else if m ≤ 28 then 51/10 else (m:ℝ)/6

namespace Residual
variable {m : ℕ} (r : Residual m)

theorem scale_lower (hm : 31 ≤ m) (ha : r.a ≤ 9/25) : 4 < (m:ℝ)*r.a^2 :=
  smallScale_lower hm r.pos ha r.budget r.median.relaxed r.factors r.closed

/-- A projected comparison with only finitely many sample points.
Here s counts full steps. The last length lies in [0,τ]. -/
def GridEstimate : Prop :=
  ∃ (s : ℕ) (z h τ β : ℝ) (v : ℕ → ℝ),
    0 ≤ z ∧ 0 ≤ h ∧ (s:ℝ)*h ≤ r.a-z ∧ r.a-z ≤ (s:ℝ)*h+τ ∧
    (∀ i ≤ s, v i ≤
      (Complex.exp ((β:ℂ)*Complex.I) * endpointF9 r.a r.w (i*h)).re) ∧
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ <
      ((m:ℝ)+1) * (quadratureSum h s v (m.descFactorial 2) (m.descFactorial 4) +
        min 0 (τ*v s - (m:ℝ)*τ^2/2))

theorem exclude_grid (hm : 4 ≤ m) (e : r.GridEstimate) : False := by
  obtain ⟨s,z,h,τ,β,v,hz,hh,hl,hu,hv,hlt⟩ := e
  exact (not_lt_of_ge (primitive_grid_comparison hm r.pos r.factors r.closed
    r.sum_norm hz hh hl hu β hv)) hlt

/-- A sufficient test using integration by parts, with either choice
of affine prefactor, or any other t satisfying t*c ≤ 1. -/
def IntegralEstimate : Prop :=
  ∃ t c h z : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ h ∧ h < 1 ∧ t*c ≤ 1 ∧ c ≤ r.a-z ∧
    (1-t*c)*‖endpointF9 r.a r.w c‖ +
      (∫ x in (0:ℝ)..c, |x-h| * partsK r.a r.w t h x * ‖endpointF9 r.a r.w x‖) +
      ‖partsD r.a r.w t h‖ * ((∫ x in c..(r.a-z), ‖endpointF9 r.a r.w x‖) +
        endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ / ((m:ℝ)+1)) < 1

theorem exclude_integral (e : r.IntegralEstimate) : False := by
  obtain ⟨t,c,h,z,hc,hc',hh,hh',ht,hz,hlt⟩ := e
  exact r.exclude_parts t hc hc' hh hh' ht hz hlt

end Residual

end
end Borcea
