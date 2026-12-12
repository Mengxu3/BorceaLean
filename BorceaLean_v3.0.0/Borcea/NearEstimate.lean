import Borcea.NearUnbounded
import Borcea.NearIntegral
import Borcea.NearReplay
import Borcea.NearEndpointSound
import Borcea.TranslatedNear

/-! All degrees m ≥ 31 with a ≤ .36. The compact comparison and
the two unbounded regions meet along closed boundaries. -/
namespace Borcea
open Real Set
noncomputable section
variable {m : ℕ}

namespace Near

theorem certified_bound (r : Residual m) (ha : r.a ≤ 9/25) (hm : 31 ≤ m)
    (hR : ‖primitiveMean r.a r.w‖ ≤ 9/10) {p q l t : ℕ} (plan : Certified p q l t)
    (hp : (p:ℝ)/1000 ≤ (m:ℝ)*r.a^2) (hq : (m:ℝ)*r.a^2 ≤ (q:ℝ)/1000)
    (hl : (l:ℝ)/10000 ≤ (primitiveMean r.a r.w).re/r.a)
    (ht : (primitiveMean r.a r.w).re/r.a ≤ (t:ℝ)/10000) :
    r.IntegralEstimate := by
  induction plan with
  | @leaf p q l t b k cap a hc =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hb,hb',hk⟩,hc⟩,he⟩ := hc
    have hD := endpoint_sound r ha hm hR hp hq hl ht hb hb' hk he
    have hI := integral_bound r ha hp hq hl ht hb' hk
    have hF := decay_bound r ha hp hl ht (x := b) (z := (b:ℝ)/200) ⟨le_rfl,le_rfl⟩ hb'
    have hbR : (b:ℝ) ≤ 200 := by exact_mod_cast hb'
    have hkR : (k:ℝ) ≤ 60 := by exact_mod_cast hk
    have hp' := r.pos
    have hh : r.a*((k:ℝ)/200) < 1 := by nlinarith
    have hb'' : r.a*((b:ℝ)/200) < 1 := by nlinarith
    refine ⟨0,r.a*((b:ℝ)/200),r.a*((k:ℝ)/200),r.a*(1-(b:ℝ)/200),
      by positivity,hb'',by positivity,hh,by simp,by linarith,?_⟩
    rw [zero_mul,sub_zero,one_mul,show r.a-r.a*(1-(b:ℝ)/200)=r.a*((b:ℝ)/200) by ring,
      intervalIntegral.integral_same,zero_add]
    have htotal : (decay p l t b b:ℝ)+(integral p q l t b k:ℝ)+(cap:ℝ) < 1000000000 := by
      unfold integral_check at hc
      exact_mod_cast of_decide_eq_true hc
    linarith only [hF,hI,hD,htotal]
  | scale v _ _ h₁ h₂ =>
    rcases le_total ((m:ℝ)*r.a^2) ((v:ℝ)/1000) with h|h
    · exact h₁ hp h hl ht
    · exact h₂ h hq hl ht
  | centre u _ _ h₁ h₂ =>
    rcases le_total ((primitiveMean r.a r.w).re/r.a) ((u:ℝ)/10000) with h|h
    · exact h₁ hp hq hl h
    · exact h₂ hp hq h ht

end Near

theorem Residual.near_unbounded (r : Residual m) (ha : r.a ≤ 9/25)
    (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10) (hs : 256 ≤ (m:ℝ)*r.a^2) :
    r.IntegralEstimate := by
  rcases le_total (55/100*r.a) (primitiveMean r.a r.w).re with h|h
  · exact r.near_ray_large ha hu hs h
  · exact r.near_gaussian ha hu hs (r.near_endpoint (by linarith) ((div_le_iff₀ r.pos).mpr h))

theorem near_estimate (m : ℕ) (hm : 31 ≤ m) (r : Residual m)
    (hu : ‖primitiveMean r.a r.w‖ < 9/10) (ha : r.a ≤ 9/25)
    (hs : 4 < (m:ℝ)*r.a^2) : r.IntegralEstimate := by
  rcases le_total 256 ((m:ℝ)*r.a^2) with h|h
  · exact r.near_unbounded ha hu.le h
  rcases le_total (2*r.a) (primitiveMean r.a r.w).re with hl|hl
  · exact r.near_ray ha hu.le hs hl
  have hl' : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg r.pos.le (add_nonneg
      (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  exact Near.certified_bound r ha hm hu.le Near.rectangles
    (by norm_num;linarith) (by norm_num;linarith)
    (by rw [Nat.cast_zero,zero_div];exact div_nonneg hl' r.pos.le)
    (by rw [div_le_iff₀ r.pos];norm_num;linarith)
end
end Borcea
