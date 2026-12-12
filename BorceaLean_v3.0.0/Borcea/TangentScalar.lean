import Borcea.BoxCheck
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The scalar tangent inequality of Section 2

The logarithmic remainder has a rational upper bound from a derivative
with a fourth-order zero. This lets the three interval comparisons use
only rational arithmetic.
-/

namespace Borcea.Tangent
open Real
noncomputable section

private theorem mono {f g : ℝ → ℝ}
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt f (g y) y)
    (hg : ∀ y : ℝ, 0 < y → 0 ≤ g y) :
    MonotoneOn f (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ioi _) ?_ ?_ ?_
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
  · exact fun y hy => hg y (interior_subset hy)

private theorem log_tangent {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    12 * log y ≤ 8*(y-1/y) - (y^2-1/y^2) := by
  let f := fun y : ℝ => 12 * log y - (8*(y-1/y) - (y^2-1/y^2))
  have hd (u : ℝ) (hp : 0 < u) : HasDerivAt f (2*(u-1)^4/u^3) u := by
    have h := hasDerivAt_id' u
    have c := hasDerivAt_const u (1:ℝ)
    have h₁ := h.sub (c.fun_div h hp.ne')
    have h₂ := (h.pow 2).sub (c.fun_div (h.pow 2) (pow_ne_zero _ hp.ne'))
    unfold f
    convert ((Real.hasDerivAt_log hp.ne').const_mul 12).sub
      ((h₁.const_mul 8).sub h₂) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have h := mono hd (fun u hp => by positivity) hy (show (1:ℝ) ∈ Set.Ioi 0 from (zero_lt_one : (0:ℝ) < 1)) hu
  norm_num [f] at h
  simpa only [one_div] using h

private theorem remainder_anti {y d : ℝ} (hy : 0 < y) (hd : y ≤ d) :
    1/d - d + 2*log d ≤ 1/y - y + 2*log y := by
  let f := fun y : ℝ => y-1/y-2*log y
  have hf (u : ℝ) (hu : 0 < u) : HasDerivAt f ((u-1)^2/u^2) u := by
    have h := hasDerivAt_id' u
    unfold f
    convert (h.sub ((hasDerivAt_const u (1:ℝ)).fun_div h hu.ne')).sub
      ((Real.hasDerivAt_log hu.ne').const_mul 2) using 1
    field_simp
    ring
  have h := mono hf (fun u hp => by positivity) hy (hy.trans_le hd) hd
  unfold f at h
  linarith

private theorem remainder_bound {y d : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hd : y ≤ d) :
    1/d - d + 2*log d ≤ (1-y)^3/(3*y) + (1-y)^4/(6*y^2) := by
  refine (remainder_anti hy hd).trans ?_
  have h : (1-y)^3/(3*y) + (1-y)^4/(6*y^2) =
      1/y-y + (8*(y-1/y)-(y^2-1/y^2))/6 := by field_simp; ring
  rw [h]
  linarith [log_tangent hy hu]

def lower (x : ℝ) := x/2 - √2 * min (x^2) (1/12) - 3*x^6

def floorD (x : ℝ) := 1-x/2-21/20*x^2

private def slope (x : ℝ) := 1/2 + 21/20*x

private def cost (x : ℝ) :=
  x^2*(slope x)^3/(3*floorD x) + x^3*(slope x)^4/(6*(floorD x)^2)

private theorem floor_anti {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    floorD b ≤ floorD x := by
  unfold floorD
  gcongr

theorem floor_pos {x : ℝ} (hx : 0 < x) (hu : x^2 ≤ 19/100) : 0 < floorD x := by
  unfold floorD
  nlinarith

private theorem cost_mono {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) (h : 0 < floorD b) :
    cost x ≤ cost b := by
  have hp := floor_anti hx hb
  have h' := h.trans_le hp
  have hb' := hx.trans_le hb
  unfold cost slope
  gcongr

private theorem bound_row {x b c : ℝ} (hx : 0 < x) (hb : x ≤ b)
    (hc : √2 * min (x^2) (1/12) ≤ c*x) (h : 0 < floorD b)
    (he : cost b < 1/2-c-3*b^5) :
    (1-floorD x)^3/(3*floorD x) + (1-floorD x)^4/(6*(floorD x)^2) < lower x := by
  have hid : 1-floorD x = x*slope x := by unfold floorD slope; ring
  have heq : (1-floorD x)^3/(3*floorD x) + (1-floorD x)^4/(6*(floorD x)^2) =
      x*cost x := by rw [hid]; unfold cost; ring
  rw [heq]
  have h₁ := mul_lt_mul_of_pos_left ((cost_mono hx hb h).trans_lt he) hx
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hb 5) hx.le
  unfold lower
  linarith only [h₁,h₂,hc]

private theorem small_sqrt : √2 ≤ 1415/1000 := by rw [Real.sqrt_le_iff]; norm_num

private theorem bound_log {x : ℝ} (hx : 0 < x) (hu : x^2 ≤ 19/100) :
    (1-floorD x)^3/(3*floorD x) + (1-floorD x)^4/(6*(floorD x)^2) < lower x := by
  have h1 : √2 * min (x^2) (1/12) ≤ (1415/1000)*(1/12) :=
    mul_le_mul small_sqrt (min_le_right _ _) (by positivity) (by norm_num)
  by_cases h : x ≤ 33/100
  · apply bound_row (c := 42/100) hx h _ (by norm_num [floorD]) (by norm_num [cost,floorD,slope])
    by_cases hs : x ≤ 29/100
    · have h2 : √2 * min (x^2) (1/12) ≤ (1415/1000)*x^2 :=
        mul_le_mul small_sqrt (min_le_left _ _) (by positivity) (by norm_num)
      linarith only [hx,h2,mul_le_mul_of_nonneg_left hs hx.le]
    · linarith
  by_cases h' : x ≤ 39/100
  · apply bound_row (c := 36/100) hx h' _ (by norm_num [floorD]) (by norm_num [cost,floorD,slope])
    linarith
  have h'' : x ≤ 436/1000 := by nlinarith
  apply bound_row (c := 304/1000) hx h'' _ (by norm_num [floorD]) (by norm_num [cost,floorD,slope])
  linarith

theorem lower_pos {x : ℝ} (hx : 0 < x) (hu : x^2 ≤ 19/100) : 0 < lower x := by
  have h := floor_pos hx hu
  have h' : 0 ≤ 1-floorD x := by unfold floorD; nlinarith
  exact lt_of_le_of_lt (by positivity) (bound_log hx hu)

theorem remainder {x d : ℝ} (hx : 0 < x) (hu : x^2 ≤ 19/100) (hd : floorD x ≤ d) :
    1/d - d + 2*log d < lower x := by
  have h' : floorD x ≤ 1 := by unfold floorD; nlinarith
  exact (remainder_bound (floor_pos hx hu) h' hd).trans_lt (bound_log hx hu)

theorem floor_distance {x R a : ℝ} (hR : 0 < R) (hx : 0 < x) (hu : x^2 ≤ 19/100)
    (h : x^2 = 1-R^2) (ha : 1-13/10*x^2-x/2 ≤ a) :
    floorD x ≤ a/R := by
  have h1 : R*(1+x^2/2) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, show R^2 = 1-x^2 by linarith]
    linarith only [show 0 ≤ x^4*(3+x^2) by positivity]
  have hx' : x ≤ 436/1000 := by nlinarith
  have h2 : floorD x ≤ (1-13/10*x^2-x/2)*(1+x^2/2) := by
    unfold floorD
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/4-x/4-13*x^2/20 by linarith)]
  have h3 : 0 ≤ 1-13/10*x^2-x/2 := by linarith
  rw [le_div_iff₀ hR]
  exact (mul_le_mul_of_nonneg_right h2 hR.le).trans
    ((by rw [mul_assoc, mul_comm _ R]; exact mul_le_of_le_one_right h3 h1 :
      (1-13/10*x^2-x/2)*(1+x^2/2)*R ≤ 1-13/10*x^2-x/2).trans ha)

/-- Supporting-line estimate with the logarithmic correction. -/
theorem scalar_tangent {d v u L : ℝ} (hp : 0 < d) (hr : 1/d - d + 2*log d ≤ L)
    (hv : v ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 + log d + (u/2)*(d*v + v/d - L) ≤ d + u*v := by
  have he : 0 ≤ d + 1/d - 2 := by
    have e : -(d-2) ≤ 1/d := (le_div_iff₀ hp).mpr (by linarith [sq_nonneg (d-1)])
    linarith
  have hb := mul_le_of_le_one_right he hv
  have hk : d*v + v/d - L - 2*v ≤ 2*(d-1-log d) := by
    rw [show v/d = (1/d)*v by ring]
    linarith only [hb,hr]
  have hg : 0 ≤ d-1-log d := sub_nonneg.mpr (log_le_sub_one_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left hk hu, mul_le_of_le_one_left hg hu']

/-- A common affine floor for all three rows in the small-degree table. -/
theorem small_floor {x R a : ℝ} (hR : 0 < R) (hx : 0 < x) (hu : x^2 ≤ 12/100)
    (h : x^2 = 1-R^2) (ha : 1-145/100*x^2 ≤ a) :
    1-111/100*x ≤ (a-7*x/10)/R := by
  have h1 : R*(1+x^2/2) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, show R^2 = 1-x^2 by linarith]
    linarith only [show 0 ≤ x^4*(3+x^2) by positivity]
  have hx' : x ≤ 347/1000 := by nlinarith
  have h2 : 1-111/100*x ≤ (1-145/100*x^2-7*x/10)*(1+x^2/2) := by
    have h3 : x^3 ≤ (347/1000:ℝ)^3 := pow_le_pow_left₀ hx.le hx' _
    have ht : 0 ≤ 41/100-95/100*x-7/20*x^2-145/200*x^3 := by linarith only [hu,hx',h3]
    linarith only [mul_nonneg hx.le ht]
  have h3 : 0 ≤ 1-145/100*x^2-7*x/10 := by linarith
  rw [le_div_iff₀ hR]
  refine (mul_le_mul_of_nonneg_right h2 hR.le).trans ?_
  rw [mul_assoc, mul_comm _ R]
  exact (mul_le_of_le_one_right h3 h1).trans (sub_le_sub_right ha _)

theorem small_remainder {x d : ℝ} (hx : 0 < x) (hu : x^2 ≤ 12/100)
    (hd : 1-111/100*x ≤ d) : 1/d - d + 2*log d ≤ 13/100*x := by
  have h : x ≤ 347/1000 := by nlinarith
  have hp : 0 < 1-111/100*x := by linarith
  refine (remainder_bound hp (by linarith) hd).trans ?_
  let cost' := fun y : ℝ =>
    y^2*(111/100)^3/(3*(1-111/100*y)) + y^3*(111/100)^4/(6*(1-111/100*y)^2)
  have hcost : cost' x ≤ 13/100 := by
    refine le_trans (b := cost' (347/1000)) ?_ (by norm_num [cost'])
    unfold cost'
    have hq : (0:ℝ) < 1-111/100*(347/1000) := by norm_num
    gcongr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcost hx.le)
  unfold cost'
  ring

end
end Borcea.Tangent
