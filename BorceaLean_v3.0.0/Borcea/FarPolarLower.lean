import Borcea.FarPolarDiag
import Borcea.FarPath
import Borcea.FarSplitBounds

/-!
# Closing the comparison with the compressed integral

The angular coincidence theorem transfers a bound on the diagonal
polynomial to the integral with independent arguments. The three errors
can then be combined by the triangle inequality.
-/
namespace Borcea.Far.Split
noncomputable section
variable {m k h : ℕ} (d : Split m k h)

theorem Zstar_identity (hm : 80 ≤ m) :
    ((h:ℂ)+1)*(1-d.ξ) * d.Zstar = ((m:ℂ)+1) * B h d.z := by
  have hne := norm_pos_iff.mp (d.delta_pos hm)
  unfold Zstar B
  field_simp

private theorem norm_succ (j : ℕ) : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]

theorem Zstar_lower (hm : 80 ≤ m)
    (hb : ∀ z : ℂ, ‖z‖ ≤ (m:ℝ)*r k → 27/100 ≤ ‖(diag h k).eval z‖) :
    27/100 ≤ ((h:ℝ)+1)*(5/4)/(m+1)*‖d.Zstar‖ := by
  have hr : 0 ≤ r k := by
    unfold r
    apply le_min _ (by norm_num)
    exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hl := lower d.z (mul_nonneg (by positivity) hr) (d.z_le hm) hb
  have he := congrArg norm (d.Zstar_identity hm)
  simp only [norm_mul,norm_succ] at he
  have hd : ‖1-d.ξ‖ ≤ 5/4 := d.delta_upper.trans (by linarith [d.ρ_le hm])
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (27/100:ℝ)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [← he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (norm_nonneg _)

/-- Exclusion whenever the three separate bounds on the origin,
connector and interpolation hold. -/
theorem contradiction (hm : 80 ≤ m)
    (hb : ∀ z : ℂ, ‖z‖ ≤ (m:ℝ)*r k → 27/100 ≤ ‖(diag h k).eval z‖)
    (hZ : ‖d.Z‖ < 1/10000) (hC : ‖d.Zstar-d.Z0‖ < 1/10000)
    (hE : ((h:ℝ)+1)*(5/4)/(m+1)*‖d.Z-d.Z0‖ < 1/4) : False := by
  let a := ((h:ℝ)+1)*(5/4)/(m+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ 5/4 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [d.size_real, Nat.cast_nonneg (α := ℝ) k]
  have ht : ‖d.Zstar‖ ≤ ‖d.Zstar-d.Z0‖ + ‖d.Z-d.Z0‖ + ‖d.Z‖ := by
    have h₁ := norm_sub_norm_le d.Zstar d.Z0
    have h₂ := norm_sub_norm_le d.Z0 d.Z
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂]
  have hz := mul_le_mul_of_nonneg_right hu (norm_nonneg d.Z)
  have hc := mul_le_mul_of_nonneg_right hu (norm_nonneg (d.Zstar-d.Z0))
  have hl := d.Zstar_lower hm hb
  change 27/100 ≤ a*‖d.Zstar‖ at hl
  change a*‖d.Z-d.Z0‖ < 1/4 at hE
  linarith only [hl,hE,hz,hc,hZ,hC,mul_le_mul_of_nonneg_left ht ha]

end
end Borcea.Far.Split
