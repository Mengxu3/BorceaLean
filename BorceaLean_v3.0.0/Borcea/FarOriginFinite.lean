import Borcea.FarOriginCap
import Borcea.FarFiniteBounds

/-! The refined enclosure and the variance bound for the finite range of §4. -/
open Finset
namespace Borcea.Far.FiniteSplit
noncomputable section

variable {m k h : ℕ} (d : FiniteSplit m k h)

theorem Q_linear : d.U/d.a ≤ d.Q := by
  unfold Q
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem Q_nonneg : 0 ≤ d.Q :=
  (div_nonneg d.U_nonneg d.a_nonneg).trans d.Q_linear

private theorem projected_factor (i : Fin h) : d.U*(d.x i).re ≤ ‖d.w i‖*d.Q := by
  have hi : ‖d.w i‖ ≤ d.U :=
    (single_le_sum (s := univ) (f := fun j => ‖d.w j‖)
      (fun j _ => norm_nonneg _) (mem_univ i)).trans d.far_cost
  refine projection_bound d.T_pos (by linarith [d.T_le]) hi (d.far i) d.Q_linear ?_
  intro h
  rw [Q,if_neg (not_lt.mpr h)]
  exact le_max_right _ _

/-- Refine the lower bound using the sum of real parts. -/
theorem delta_refined : 1-min d.ρ (d.Q/(h:ℝ)) ≤ ‖1-d.ξ‖ := by
  have hr : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by have := d.h_three; omega)
  rcases d.U_nonneg.eq_or_lt with he | he
  · have hz : d.ρ = 0 := by simp [ρ,ω,← he]
    rw [min_eq_left (hz.trans_le (div_nonneg d.Q_nonneg hr.le))]
    exact d.delta_lower
  have ht := sum_le_sum (s := univ) (fun i _ => d.projected_factor i)
  rw [← mul_sum, ← sum_mul, ← Complex.re_sum, d.x_center] at ht
  have hh := le_of_mul_le_mul_left (ht.trans
    (mul_le_mul_of_nonneg_right d.far_cost d.Q_nonneg)) he
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hh
  have hu : d.ξ.re ≤ d.Q/h := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  have hv : d.ξ.re ≤ d.ρ := (Complex.re_le_norm _).trans d.ξ_le
  have hp := Complex.re_le_norm (1-d.ξ)
  rw [Complex.sub_re, Complex.one_re] at hp
  exact (sub_le_sub_left (le_min hv hu) 1).trans hp

theorem x_cap (i : Fin h) : ‖d.x i‖ ≤ d.σ := by
  rw [x,σ,reciprocal8]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_of_nonneg d.a_nonneg, norm_inv, ← div_eq_mul_inv]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left d.a_nonneg d.T_pos (d.far i))

/-- The capped sum argument works with any integer p. The choice in
the paper is the floor of ω/σ. -/
theorem V_refined {lo hi : ℝ} (hl : lo ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ hi) (p : ℕ) :
    d.V ≤ (p:ℝ)*d.σ^2 + (d.ω-p*d.σ)^2 -
      (h:ℝ)*(max 0 (max (lo-1) (1-hi)))^2 := by
  have hs : 0 ≤ d.σ := add_nonneg zero_le_one (div_nonneg d.a_nonneg d.T_pos.le)
  have hb := capped_mass univ (fun i => ‖d.x i‖) hs (fun _ => norm_nonneg _) d.x_cap d.sum_x p
  have ha := norm_sub_norm_le (1:ℂ) d.ξ
  have hc := norm_sub_le (1:ℂ) d.ξ
  rw [norm_one] at ha hc
  have hx : max 0 (max (lo-1) (1-hi)) ≤ ‖d.ξ‖ := by
    exact max_le (norm_nonneg _) (max_le (by linarith) (by linarith))
  change variance d.x d.ξ ≤ _
  rw [variance_eq d.x_center]
  exact sub_le_sub hb (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_left _ _) hx _) (Nat.cast_nonneg h))

end
end Borcea.Far.FiniteSplit
