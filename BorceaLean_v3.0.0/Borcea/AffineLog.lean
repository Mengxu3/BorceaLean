import Borcea.AffineEngine
import Mathlib

/-! # Elementary rational logarithm bounds for the endpoint table -/

namespace Borcea.Affine
noncomputable section

def poly (s : ℝ) := 2*s + 2/3*s^3 + 2/5*s^5 + 2/7*s^7

private theorem log_gap {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    poly s ≤ Real.log ((1+s)/(1-s)) ∧
    (s ≤ 1/3 → Real.log ((1+s)/(1-s)) ≤ poly s + s^9/4) := by
  have hp : 0 < 1-s := by linarith
  rw [Real.log_div (by positivity) hp.ne']
  rcases eq_or_lt_of_le hs with h|h
  · simp [← h, poly]
  let f (t : ℝ) := Real.log (1+t)-Real.log (1-t)-poly t
  let g (t : ℝ) := 2*t^8 / ((1+t)*(1-t))
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 s) : HasDerivAt f (g t) t := by
    have h₁ : 0 < 1+t := by linarith [ht.1]
    have h₂ : 0 < 1-t := by linarith [ht.2]
    have d := hasDerivAt_id' t
    have dp := (((d.const_mul 2).add ((d.pow 3).const_mul (2/3))).add
      ((d.pow 5).const_mul (2/5))).add ((d.pow 7).const_mul (2/7))
    have hder := (((d.const_add 1).log h₁.ne').sub ((d.const_sub 1).log h₂.ne')).sub dp
    unfold f g poly
    convert hder using 1
    field_simp
    ring
  have hc : ContinuousOn f (Set.Icc 0 s) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hf : f 0 = 0 := by simp [f, poly]
  constructor
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h hc
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    have hg : 0 ≤ g t := by
      have ht₀ := ht.1
      have ht₁ : 0 < 1-t := by linarith [ht.2]
      unfold g
      positivity
    rw [he, hf, sub_zero, sub_zero, le_div_iff₀ h, zero_mul] at hg
    exact sub_nonneg.mp hg
  · intro hsmall
    let F (t : ℝ) := t^9/4-f t
    let G (t : ℝ) := 9*t^8/4-g t
    have hD (t : ℝ) (ht : t ∈ Set.Icc 0 s) : HasDerivAt F (G t) t := by
      simpa [F, G] using (((hasDerivAt_id' t).pow 9).div_const 4).sub (hd t ht)
    have hC : ContinuousOn F (Set.Icc 0 s) :=
      fun t ht => (hD t ht).continuousAt.continuousWithinAt
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G h hC
      (fun t ht => hD t (Set.Ioo_subset_Icc_self ht))
    have hg : 0 ≤ G t := by
      have ht₀ := ht.1
      have ht₁ : 0 < 1-t := by linarith [ht.2]
      have h₁ : 0 ≤ 1-9*t^2 := by nlinarith [ht.2]
      unfold G g
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg h₁ (show 0 ≤ t^8 by positivity)]
    rw [he, sub_zero, le_div_iff₀ h, zero_mul] at hg
    simp only [F, hf, zero_pow (by decide : 9 ≠ 0), zero_div, sub_zero] at hg
    dsimp only [f] at hg
    linarith only [hg]

private theorem log_arg {z : ℝ} (hz : 1 ≤ z) :
    poly ((z-1)/(z+1)) ≤ Real.log z ∧
    (z ≤ 2 → Real.log z ≤ poly ((z-1)/(z+1)) + ((z-1)/(z+1))^9/4) := by
  have hp : 0 < z+1 := by linarith
  have h := log_gap (div_nonneg (sub_nonneg.mpr hz) hp.le)
    ((div_lt_one hp).mpr (by linarith))
  have he : (1+(z-1)/(z+1))/(1-(z-1)/(z+1)) = z := by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))).ne']
    field_simp
    ring
  rw [he] at h
  exact ⟨h.1, fun hz' => h.2 ((div_le_iff₀ hp).mpr (by linarith))⟩

theorem log_lower {H : ℝ} (hH : 1 ≤ H) :
    poly ((H-1)/(H+1)) ≤ Real.log H := (log_arg hH).1


private theorem round_log (a b : Nat) (hb : 0 < b) :
    poly ((a:ℝ)/b) + ((a:ℝ)/b)^9/4 ≤
      ((↑(((840*a*b^8 + 280*a^3*b^6 + 168*a^5*b^4 + 120*a^7*b^2 + 105*a^9)*
          100000000)/(420*b^9) : Nat) : ℝ)+1)/100000000 := by
  let P := 840*a*b^8 + 280*a^3*b^6 + 168*a^5*b^4 + 120*a^7*b^2 + 105*a^9
  let Q := 420*b^9
  have hq : 0 < Q := by unfold Q; positivity
  have h : (P:ℝ)*100000000 ≤ (Q:ℝ)*(((P*100000000/Q:Nat):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (P*100000000) hq).le
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have he : poly ((a:ℝ)/b) + ((a:ℝ)/b)^9/4 = (P:ℝ)/Q := by
    dsimp only [P,Q,poly]
    push_cast
    field_simp
    ring
  rw [he,div_le_div_iff₀ (by exact_mod_cast hq) (by norm_num), mul_comm _ (Q:ℝ)]
  exact h

theorem log_upper {p k : Nat} (hl : 2^k ≤ p) (hu : p ≤ 2*2^k) :
    Real.log ((p:ℝ)/M) ≤ (logUp p k:ℝ)/100000000 - 20 := by
  have h₂ : 0 < (2:ℝ)^k := by positivity
  have hl' : (2:ℝ)^k ≤ p := by exact_mod_cast hl
  have hu' : (p:ℝ) ≤ 2*2^k := by exact_mod_cast hu
  have hp := h₂.trans_le hl'
  have hh := (log_arg ((one_le_div h₂).mpr hl')).2 ((div_le_iff₀ h₂).mpr hu')
  have he : ((p:ℝ)/2^k-1)/((p:ℝ)/2^k+1) =
      ((p-2^k:Nat):ℝ)/((p+2^k:Nat):ℝ) := by
    rw [Nat.cast_sub hl]
    push_cast
    field_simp
  rw [he] at hh
  have hb := hh.trans (round_log _ _ (by positivity))
  rw [Real.log_div hp.ne' h₂.ne', Real.log_pow] at hb
  have hm : (M:ℝ) = 2^24 := by norm_num [M]
  rw [hm, Real.log_div hp.ne' (by positivity), Real.log_pow]
  unfold logUp
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
  have hlog : Real.log 2 ≤ 69314719/100000000 := by linarith [Real.log_two_lt_d9]
  linarith only [hb, Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (k:ℝ) by positivity)]

end
end Borcea.Affine
