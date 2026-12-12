import Borcea.TurnGeometry
import Borcea.TurnPrimitive
import Borcea.TurnMesh

/-! Put the endpoint product and the two estimates on the line together. -/
namespace Borcea.Seven.Turn.Dir
open Central

variable {v : Dir} {d : Region} {e : Ep} {m : ℕ} {r : Residual m}

set_option maxHeartbeats 500000 in
private theorem strict (hv : v.Good) (h : v.check d e = true) :
    rd (v.endpoint d) +
      (d.M:ℝ)*(v.step (rd d.b))^2/2 * rd (v.mesh d v.N) +
      d.M*rd (normCap d)*rd (v.ep d e)/((d.M:ℝ)+1) < 1 := by
  have hs : v.step (rd d.b) = ((d.b*v.c:ℕ):ℝ) / v.T := by
    simpa using step_cast v d.b 1
  have ht : 0 < (v.T:ℝ) := by exact_mod_cast tpos hv
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : 2*((d.M:ℝ)+1)*(v.T:ℝ)^2*S*v.endpoint d +
      d.M*((d.M:ℝ)+1)*S*((d.b:ℝ)*v.c)^2*v.mesh d v.N +
      2*d.M*(v.T:ℝ)^2*normCap d*v.ep d e < 2*((d.M:ℝ)+1)*(v.T:ℝ)^2*(S:ℝ)^2 := by
    exact_mod_cast h.2
  rw [hs]
  unfold rd
  unfold S at hi
  push_cast at hi ⊢
  field_simp
  linarith only [hi]

theorem contra_of_endpoint (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hv : v.Good) (h : v.check d e = true)
    (he : endpointPi9 r.a r.w *
      ‖(targetPolynomial (r.a:ℂ) r.y).eval
        ((r.a:ℂ)-((r.a*v.cos:ℝ):ℂ)*v.line (primitiveMean r.a r.w))‖ ≤ rd (v.ep d e)) :
    False := by
  let z := primitiveMean r.a r.w
  let b := v.line z
  let q := factors r b
  let u := (b*z).re
  have hb : ‖b‖ = 1 := line_unit hv z
  have hu : v.low d ≤ u := low_bound v hd
  have hu' : u ≤ 9/10 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,hb,one_mul]
    exact hn
  have hu1 : u ≤ 1 := hu'.trans (by norm_num)
  have hq : ∀ i, ‖q i‖ ≤ 1 := unit_factors r hb
  have hm := r.positive_degree
  have havg : u = (∑ i, (q i).re) / (m:ℝ) := mean_real r b
  have hl : ‖L q (r.a*v.cos)‖ ≤ rd (v.endpoint d) := by
    refine endpoint_bound hv hu hu1 hd.a hd.b ?_
    rw [hd.M]
    exact boundL hm hq havg _
  have hc : Continuous (fun x => ‖H q x‖/(m:ℝ)) := (contH q).norm.div_const _
  have hi := mesh_bound hv hu hu1 hd.a hd.b hc (by
    rw [hd.M]
    exact fun _ hx => boundH hm hq havg hu' hx)
  have hs := strict hv h
  rw [hd.M] at hs hi
  have hp := comparison r hb (mul_nonneg r.pos.le v.cos_nonneg)
  apply (not_le.mpr hs)
  refine hp.trans (add_le_add (add_le_add hl hi) (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_bound hd hn) (Nat.cast_nonneg _))
    he (mul_nonneg (endpointPi_nonneg9 _ _) (norm_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (rd_nonneg _))

end Borcea.Seven.Turn.Dir
