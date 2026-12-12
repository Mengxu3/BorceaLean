import Borcea.CentralRadialRatio
import Borcea.CentralMomentSmall
import Borcea.CentralMomentLarge
import Borcea.CutoffScale

/-! Certified radial bounds on every prefix of a central integration ray. -/
namespace Borcea.Central.Box
noncomputable section
variable {d : Box} {m : ℕ} {r : Residual m}

theorem moment_bound (hd : d.Inside r) :
    val d.moment ≤ radialMoment r.a r.w + 2*(primitiveMean r.a r.w).re/r.a := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  unfold moment
  dsimp only
  split
  next h =>
    have h₀ : val d.b^2+val d.b ≤ 1 := by
      have hs : (d.b:ℝ)^2+d.b*10000000000 ≤ 10000000000^2 := by
        unfold S at h
        exact_mod_cast h
      unfold val
      linarith only [hs]
    have hb : r.a^2+r.a ≤ 1 :=
      le_trans (add_le_add (pow_le_pow_left₀ r.pos.le hd.b 2) hd.b) h₀
    have h₁ := (le_max_right _ _).trans
      (radial_moment_lower r.positive_degree r.pos hb r.closed r.sum_norm)
    rw [show val S = 1 by norm_num [val,S]]
    rw [← mul_div_assoc] at h₁
    linarith only [h₁]
  next h =>
    have hb : r.a ≤ 2 := hd.b.trans (by
      have h₁ : (d.b:ℝ) ≤ 20000000000 := by exact_mod_cast hd.bmax
      unfold val
      linarith only [h₁])
    have hs := (div_le_iff₀ hm).mpr (r.energy_ge_sum.trans_eq
      ((congrArg id (show r.energy = (radialMoment r.a r.w +
        2*(primitiveMean r.a r.w).re/r.a)*m from mul_comm _ _))))
    rw [vmax,vmax,show val (S/4) = 1/4 by norm_num [val,S]]
    apply max_le
    · apply (mul_le_mul_iff_right₀ hm).mp
      have hlow := r.energy_lower hb
      unfold Residual.energy at hlow
      linarith only [hlow]
    exact (max_le (small_moment hd) (large_moment hd)).trans hs

theorem variance_bound (hd : d.Inside r) :
    val d.variance ≤ radialMoment r.a r.w := by
  have hv : 0 ≤ radialMoment r.a r.w := div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine rad_sub hv ?_
  have ha : 0 < d.a := lt_of_lt_of_le (by norm_num) hd.amin
  have hp : 0 < val d.a := by unfold val; positivity
  have hl : 2*(primitiveMean r.a r.w).re/r.a ≤ val (2*d.r*S/d.a+1) := by
    have h₁ : 2*(primitiveMean r.a r.w).re/r.a ≤ 2*val d.r/val d.a :=
      div_le_div₀ (by have := vnonneg d.r; positivity)
        (mul_le_mul_of_nonneg_left hd.re (by norm_num)) hp hd.a
    refine h₁.trans (le_trans ?_ (vquo _ _ ha))
    unfold val S
    push_cast
    field_simp
    exact le_rfl
  linarith only [hl,moment_bound hd]

theorem q_bound (hd : d.Inside r) {y : ℕ} (hy : 0 < y) (hy' : y ≤ d.a)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ val y) : Bound r x (val (d.q y)*x^2) :=
  q_with_variance hd (variance_bound hd) hy hy' hx hx'

end
end Borcea.Central.Box
