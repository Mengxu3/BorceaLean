import Borcea.CentralStepsCode
import Borcea.CentralPlaneBound
import Borcea.CentralRadial

/-! # Lower bounds over a closed interval of the central mesh -/

namespace Borcea.Central.Box
variable {m : ℕ} {r : Residual m} {d : Box} {x : ℝ} {X Y : ℕ}

private theorem value_sub (p q : ℕ) : val p - val q ≤ val (p-q) := by
  unfold val
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_cast_upper _ _) (by norm_num)

private theorem interval_radius (k : ℕ) (hx : val X ≤ x) (hy : x ≤ val Y) :
    |x-(k:ℝ)/100| ≤ val (max (k*100000000-X) (Y-k*100000000)) := by
  have he : (k:ℝ)/100 = val (k*100000000) := by unfold val;push_cast;ring
  rw [vmax,he]
  apply abs_le.mpr
  constructor
  · apply neg_le.mpr
    rw [neg_sub]
    exact (sub_le_sub_left hx _).trans ((value_sub _ _).trans (le_max_left _ _))
  · exact (sub_le_sub_right hy _).trans ((value_sub _ _).trans (le_max_right _ _))

private theorem times_square {q : ℕ} (hx : val X ≤ x) :
    val (q*X*X/(S*S)) ≤ val q*x^2 := by
  refine le_trans (rad_floor _ _ (by decide : 0 < S*S)) (le_trans ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnonneg _) hx 2) (vnonneg _)))
  unfold S val
  push_cast
  exact le_of_eq (by ring)

theorem step_bound (hd : d.Inside r) {X Y : ℕ} {e : Rule} (ho : d.stepOK X Y e = true)
    {x : ℝ} (hx : val X ≤ x) (hy : x ≤ val Y) (ha : x ≤ r.a) :
    Bound r x (val (d.step X Y e)) := by
  have hx₀ := (vnonneg _).trans hx
  cases e with
  | zero => simpa only [step,val,Nat.cast_zero,zero_div] using bound_zero r hx₀ ha
  | radial =>
    rw [stepOK,decide_eq_true_eq] at ho
    exact (q_bound hd ho.1 ho.2 hx₀ hy).weaken (times_square hx)
  | ratio p =>
    rw [stepOK,decide_eq_true_eq] at ho
    obtain ⟨hp,hu,hy',ha'⟩ := ho
    have ht : x ≤ val (p.p.Y*100000000) := hy.trans (by unfold val;gcongr)
    exact (ratio_bound hd p hx ht hp hu ha').weaken (times_square hx)
  | shift p => exact planeBound_bound hd p hx₀ ha (interval_radius _ hx hy)

end Borcea.Central.Box
