import Borcea.ExteriorRectangles
import Borcea.ExteriorTail
import Borcea.Coverage

/-! Every accepted rational box gives the integral estimate at each
configuration that it contains. -/
open Real Set MeasureTheory
namespace Borcea.Exterior.Range
noncomputable section
variable {m : ℕ} {r : Residual m} {d : Range} {g : Grid}

private theorem scaled_endpoint {P E a : ℝ} (ha : 0 < a) (hp : 0 ≤ P) (he : P ≤ E*a) :
    ((m:ℝ)/a)*(P/((m:ℝ)+1)) ≤ E := by
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left (hp.trans he) ha
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m),mul_nonneg hE ha.le]

private theorem join_terminal {L M D I P S : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hI : 0 ≤ I) (hP : 0 ≤ P) (hM : D ≤ L*M) (hS : L*(I+P) ≤ S) :
    D*(I+P) ≤ M*S := by
  have hm : 0 ≤ M := nonneg_of_mul_nonneg_right (hD.trans hM) hL
  refine (mul_le_mul_of_nonneg_right hM (add_nonneg hI hP)).trans ?_
  rw [mul_comm L,mul_assoc]
  exact mul_le_mul_of_nonneg_left hS hm

theorem Covers.terminal (hr : d.Covers r) (hm : 29 ≤ m)
    (ha : 2 ≤ r.a) (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hrad : Radial r) (hv : d.Valid g) :
    ‖partsD r.a r.w (1/r.a) g.h‖ *
      ((∫ x in (g.c:ℝ)..(r.a-shift r.a), ‖endpointF9 r.a r.w x‖) +
       endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (shift r.a:ℂ)‖ / ((m:ℝ)+1)) ≤
      (Mbox g.h d.T d.B d.L:ℝ)*((d.U:ℝ)*(meshCost g.n (2*g.n-g.k) (d.last g):ℝ) +
          (d.rest:ℝ)+(d.endpoint:ℝ)) := by
  have hp : 0 < (m:ℝ)/r.a := div_pos (by exact_mod_cast r.positive_degree) r.pos
  have hz : (g.c:ℝ) ≤ r.a-shift r.a := by linarith [hv.cutoff,shift_le ha]
  have hn := intervalIntegral.integral_nonneg (μ:=volume) hz
    (fun x _ => norm_nonneg (endpointF9 r.a r.w x))
  have ht := hr.endpoint hm ha hmean
  have he := scaled_endpoint (m:=m) r.pos
    (mul_nonneg (endpointPi_nonneg9 _ _) (norm_nonneg _)) ht
  refine join_terminal hp (norm_nonneg _) hn
    (div_nonneg (mul_nonneg (endpointPi_nonneg9 _ _) (norm_nonneg _)) (by positivity))
    (Mbox_bound r hv.h hv.H hr.T hr.B hv.L hr.L) ?_
  rw [mul_add]
  refine add_le_add ?_ he
  have hf := (endpointF_continuous9 r.a r.w).norm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) g.c (min 2 (r.a-shift r.a)))
    (hf.intervalIntegrable _ (r.a-shift r.a)),mul_add]
  exact add_le_add (hr.suffix ha hv) (hr.rest_bound hv.L hrad)

theorem Covers.integral (hr : d.Covers r) (hm : 29 ≤ m)
    (ha : 2 ≤ r.a) (hmean : ‖primitiveMean r.a r.w‖ ≤ 9/10) (hrad : Radial r)
    (ok : d.accept g = true) : r.IntegralEstimate := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hv := Valid.of_bool ok.1
  have hl : (0:ℚ) ≤ g.c := by unfold Grid.c; positivity
  have hc : (0:ℝ) ≤ g.c := by exact_mod_cast hl
  have hc' : (g.c:ℝ) < 1 := by linarith [hv.cutoff]
  have hh : (0:ℝ) ≤ g.h := by exact_mod_cast hv.h
  have hh' : (g.h:ℝ) < 1 := by
    have hh₀ : (g.h:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hv.H
    linarith
  have ht : 1/r.a*(g.c:ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ r.pos]
    linarith
  have hz : (g.c:ℝ) ≤ r.a-shift r.a := by linarith [shift_le ha]
  refine ⟨1/r.a,g.c,g.h,shift r.a,hc,hc',hh,hh',ht,hz,?_⟩
  have hs : (d.score g:ℝ) < 1 := by exact_mod_cast ok.2
  have hb := hr.product ha hv hl le_rfl le_rfl hz
  have he : 1-1/r.a*(g.c:ℝ) ≤ 1-(d.t:ℝ)*(g.c:ℝ) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hr.t hc) _
  have hh₀ := mul_le_mul he hb (norm_nonneg _) ((sub_nonneg.mpr ht).trans he)
  refine lt_of_le_of_lt ?_ hs
  unfold score
  push_cast
  exact add_le_add (add_le_add hh₀ (hr.prefix ha hv)) (hr.terminal hm ha hmean hrad hv)

end
end Borcea.Exterior.Range
