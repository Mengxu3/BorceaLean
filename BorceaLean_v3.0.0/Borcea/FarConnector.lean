import Borcea.FarPath
import Borcea.FarSplitBounds

/-! Polynomial primitives and the connecting segment in Section 4. -/
open Polynomial MeasureTheory Real
namespace Borcea.Far
noncomputable section

private theorem primitive (p : Polynomial ℂ) : ∃ q, derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    exact ⟨u+v,by rw [map_add, hu,hv]⟩
  | monomial n a =>
    have h : (↑(n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact ⟨monomial (n+1) (a/(↑(n+1:ℕ):ℂ)), by
      rw [derivative_monomial, Nat.add_sub_cancel,div_mul_cancel₀ _ h]⟩

private theorem segment (p : Polynomial ℂ) (a v : ℂ) :
    (∫ t in (0:ℝ)..1, p.derivative.eval (a+(t:ℂ)*v)*v) = p.eval (a+v) - p.eval a := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => p.eval (a+(t:ℂ)*v))
      (p.derivative.eval (a+(x:ℂ)*v)*v) x := by
    have hh : HasDerivAt (fun z : ℂ => a+z*v) v (x:ℂ) := by
      simpa using ((hasDerivAt_id' (x:ℂ)).mul_const v).const_add a
    exact ((p.hasDerivAt (a+(x:ℂ)*v)).comp (x:ℂ) hh).comp_ofReal
  have hc : Continuous (fun t : ℝ => p.derivative.eval (a+(t:ℂ)*v)*v) :=
    (p.derivative.continuous.comp (by fun_prop : Continuous (fun t : ℝ => a+(t:ℂ)*v))).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp

theorem triangle (p : Polynomial ℂ) (u : ℂ) :
    u*(∫ t in (0:ℝ)..1, p.eval ((t:ℂ)*u)) - (∫ t in (0:ℝ)..1, p.eval (t:ℂ)) =
      ∫ t in (0:ℝ)..1, p.eval (1+(t:ℂ)*(u-1))*(u-1) := by
  obtain ⟨q,rfl⟩ := primitive p
  have h₁ := segment q 0 u
  have h₂ := segment q 0 1
  simp only [zero_add,intervalIntegral.integral_mul_const,mul_one] at h₁ h₂
  rw [mul_comm u,h₁,h₂,segment,add_sub_cancel]
  ring

namespace Split
variable {m k h : ℕ} (d : Split m k h)

def nearPoly := ∏ i, (1-Polynomial.X+Polynomial.X*C (d.y i))
def pathPoly := d.nearPoly * (1-Polynomial.X+Polynomial.X*C d.ξ)^h

theorem path_eval (z : ℂ) :
    d.pathPoly.eval z = (∏ i, (1-z+z*d.y i)) * (1-z+z*d.ξ)^h := by
  simp only [nearPoly,pathPoly,eval_mul,eval_prod,eval_add,eval_sub,eval_one,eval_X,eval_C,eval_pow]

theorem scale_eval (hm : 80 ≤ m) (t : ℂ) :
    d.pathPoly.eval (t*(1-d.ξ)⁻¹) = (1-t)^h * ∏ i, (1-t*d.z i) := by
  have hn := norm_pos_iff.mp (d.delta_pos hm)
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

theorem connect (hm : 80 ≤ m) :
    d.Zstar-d.Z0 = ((m:ℂ)+1)*(∫ t in (0:ℝ)..1, d.connector t) := by
  have he := triangle d.pathPoly (1-d.ξ)⁻¹
  simp_rw [d.scale_eval hm, d.path_eval, mul_assoc] at he
  simp only [Zstar,Z0,connector, d.path_eval, mul_assoc, ← mul_sub]
  exact congrArg (((m:ℂ)+1)*·) he

end Split
end
end Borcea.Far
