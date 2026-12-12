import Borcea.Radial
import Borcea.Kernel
import Borcea.Remaining

/-! A common scale for the radial product and the kernel in the middle annulus. -/
namespace Borcea.Residual
open Real
noncomputable section
variable {m : ℕ} (r : Residual m)

def energy : ℝ := (m:ℝ)*(radialMoment r.a r.w + 2*(primitiveMean r.a r.w).re/r.a)

private theorem identityX {a : ℝ} (ha : 0 < a) (q : ℂ) :
    a*‖q‖^2 = a*(radialX a q)^2 + 2*q.re + 2*radialX a q := by
  have he : ‖1 - (a : ℂ) * q‖ ^ 2 = 1 - 2 * a * q.re + a ^ 2 * ‖q‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [← radialX_end ha] at he
  apply (mul_left_cancel₀ ha.ne')
  linarith only [he]

theorem energy_ge_sum : (∑ i, ‖reciprocal8 r.a r.w i‖^2) ≤ r.energy := by
  have hp := r.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => identityX hp (reciprocal8 r.a r.w i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have hμ : (primitiveMean r.a r.w).re = (∑ i, (reciprocal8 r.a r.w i).re) / (m:ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  unfold energy radialMoment
  rw [hμ]
  have hx := radialX_sum hp r.closed r.sum_norm
  field_simp
  linarith only [he,hx]

private theorem quarter (hb : r.a ≤ 2) (i : Fin m) :
    r.a^2/4 ≤ r.a^2*(radialX r.a (reciprocal8 r.a r.w i))^2 +
      2*r.a*(reciprocal8 r.a r.w i).re + 2*(‖r.w i‖-1) := by
  let t := ‖reciprocal8 r.a r.w i‖
  let d := ‖(r.a:ℂ)-r.w i‖
  have hp := r.pos
  have hX := radialX_end hp (reciprocal8 r.a r.w i)
  rw [primitive_far_factor r.closed] at hX
  have hid := congrArg (fun x => r.a*x) (identityX hp (reciprocal8 r.a r.w i))
  dsimp only at hid
  have hr : r.a^2/4 ≤ r.a^2*t^2 + 2*‖r.w i‖*(1-t) := by
    have ht : t ≤ 1 := primitive_reciprocal_le r.closed i
    rcases le_total (1/2) t with h|h
    · have ht' : 1/4 ≤ t^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg r.a),
        mul_nonneg (norm_nonneg (r.w i)) (sub_nonneg.mpr ht)]
    have hd : 0 < d := zero_lt_one.trans_le (r.closed i)
    have htd : t*d = 1 := by
      unfold t reciprocal8
      rw [norm_inv]
      exact inv_mul_cancel₀ hd.ne'
    have hd' : d ≤ 2+‖r.w i‖ := by
      have hh := norm_sub_le (r.a:ℂ) (r.w i)
      rw [Complex.norm_of_nonneg hp.le] at hh
      exact hh.trans (by linarith)
    have hl : 4-4*t ≤ d := by
      apply (mul_le_mul_iff_left₀ hd).mp
      linarith only [htd,sq_nonneg (d-2)]
    have ht0 : 0 ≤ t := norm_nonneg _
    have hsq : t^2 ≤ 1/4 := by nlinarith
    have hasq : r.a^2 ≤ 4 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hasq (sub_nonneg.mpr hsq),
      sq_nonneg (2*t-1),hl,hd',mul_le_mul_of_nonneg_left h (norm_nonneg (r.w i))]
  unfold t at hr
  linarith only [hX,hid,hr]

theorem energy_lower (hb : r.a ≤ 2) : (m:ℝ)/4 ≤ r.energy := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.quarter hb i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hp := r.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hμ : (primitiveMean r.a r.w).re = (∑ i, (reciprocal8 r.a r.w i).re) / (m:ℝ) := by
    unfold primitiveMean
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  unfold energy radialMoment
  rw [hμ]
  field_simp
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hs,r.sum_norm]

private theorem cutoff_factor {x : ℝ} (hx : 0 ≤ x) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    1-x ≤ ‖1-(x:ℂ)*q‖ := by
  have hh := norm_sub_norm_le (1:ℂ) ((x:ℂ)*q)
  rw [norm_one,norm_mul,Complex.norm_of_nonneg hx] at hh
  linarith only [hh,mul_le_of_le_one_right hx hq]

theorem energy_kernel {x h : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 12/100)
    (hh : 0 ≤ h) (hh' : h ≤ 15/1000) :
    partsK r.a r.w 0 h x ≤ 116/100*r.energy := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r.energy_ge_sum (by norm_num : (0:ℝ) ≤ 116/100))
  rw [partsK,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hq := primitive_reciprocal_le r.closed i
  have h₁ : 88/100 ≤ ‖1-(x:ℂ)*reciprocal8 r.a r.w i‖ :=
    le_trans (by linarith) (cutoff_factor hx hq)
  have h₂ : 985/1000 ≤ ‖1-(h:ℂ)*reciprocal8 r.a r.w i‖ :=
    le_trans (by linarith) (cutoff_factor hh hq)
  have hd := mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)
  rw [Complex.ofReal_zero,sub_zero,norm_mul,←sq,div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖reciprocal8 r.a r.w i‖),
    sq_nonneg ‖reciprocal8 r.a r.w i‖]
end
end Borcea.Residual
