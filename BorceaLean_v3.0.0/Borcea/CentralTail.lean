import Borcea.CentralTailCode
import Borcea.CentralSteps
import Borcea.CentralRate

/-! # Rectangular upper sums for the final interval of integration

The exact endpoint depends on the value of the radius within its box.
Only the last rectangle meeting the interval needs to be shortened.
All later rectangles contribute nonnegative costs.
-/
namespace Borcea.Central.Box
open MeasureTheory

variable {m : ℕ} {r : Residual m} {d : Box}

private theorem tail_rectangle (hd : d.Inside r) {X Y : ℕ} {e : Rule}
    (hXY : X ≤ Y) (he : d.stepOK X Y e = true) {u : ℝ}
    (hx : val X ≤ u) (hy : u ≤ val Y) (hu : u ≤ r.a) :
    m * (∫ x in val X..u, ‖endpointF9 r.a r.w x‖) ≤
      val ((Y-X)*rateUp d.M d.N (d.step X Y e)/S+1) := by
  let R := rateUp d.M d.N (d.step X Y e)
  have hN : 0 < d.N := lt_of_lt_of_le (by decide) (hd.lower.trans (hd.M.trans hd.N))
  have hR : rate m (val (d.step X Y e)) ≤ val R :=
    rateUp_bound (by exact_mod_cast hd.M) (Or.inr (by exact_mod_cast hd.N))
      le_rfl (Or.inl hN)
  have hc := (continuous_const (y := (m:ℝ))).mul (endpointF_continuous9 r.a r.w).norm
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ _x in val X..u, val R := by
      apply intervalIntegral.integral_mono_on hx (hc.intervalIntegrable _ _) intervalIntegrable_const
      intro x hx'
      exact (mul_le_mul_of_nonneg_left
        (step_bound hd he hx'.1 (hx'.2.trans hy) (hx'.2.trans hu))
        (Nat.cast_nonneg m)).trans hR
    _ = (u-val X)*val R := by rw [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ (val Y-val X)*val R := mul_le_mul_of_nonneg_right (sub_le_sub_right hy _) (vnonneg _)
    _ ≤ val ((Y-X)*R/S+1) := by
      refine le_trans ?_ (vquo ((Y-X)*R) S (by decide))
      unfold S val
      rw [Nat.cast_mul, Nat.cast_sub hXY]
      push_cast
      exact le_of_eq (by ring)

private theorem tail_aux (hd : d.Inside r) {c z : ℕ} {s : List Step}
    (hc : val c ≤ r.a - val z) (ho : d.tailOK c z s = true) :
    m * (∫ x in val c..(r.a-val z), ‖endpointF9 r.a r.w x‖) ≤
      val (d.tailCost c s) := by
  induction s generalizing c with
  | nil =>
    rw [tailOK,decide_eq_true_eq] at ho
    have hv : r.a - val z ≤ val c := by
      refine (sub_le_sub_right hd.b _).trans ?_
      unfold val
      rw [← sub_div]
      exact div_le_div_of_nonneg_right
        ((sub_cast_upper _ _).trans (by exact_mod_cast ho)) (by norm_num)
    rw [le_antisymm hv hc, intervalIntegral.integral_same, mul_zero]
    exact vnonneg _
  | cons a s ih =>
    obtain ⟨Y,e⟩ := a
    rw [tailOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hY,he⟩,hs⟩ := ho
    rw [tailCost,vadd]
    have hu := sub_le_self r.a (vnonneg z)
    rcases le_total (val Y) (r.a-val z) with h|h
    · have hY' : val c ≤ val Y := by unfold val; gcongr
      have hf := (endpointF_continuous9 r.a r.w).norm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ (val Y)) (hf.intervalIntegrable _ _), mul_add]
      exact add_le_add (tail_rectangle hd hY he hY' le_rfl (h.trans hu)) (ih h hs)
    · exact (tail_rectangle hd hY he hc h hu).trans (le_add_of_nonneg_right (vnonneg _))

theorem tail_bound (hd : d.Inside r) {c z : ℕ} {s : List Step}
    (hz : c+z ≤ d.a) (ho : d.tailOK c z s = true) :
    m * (∫ x in val c..(r.a-val z), ‖endpointF9 r.a r.w x‖) ≤
      val (d.tailCost c s) := by
  refine tail_aux hd (le_sub_iff_add_le.mpr ?_) ho
  rw [← vadd]
  exact le_trans (by unfold val; gcongr) hd.a

end Borcea.Central.Box
