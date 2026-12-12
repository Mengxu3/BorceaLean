import Borcea.Projection

/-!
# Projecting a logarithmic disk in horizontal strips

The bounds on the radius, height, phase and modulus can be supplied
independently. The number of strips can be any positive integer.
-/
namespace Borcea.Projection
noncomputable section
variable {z w : ℂ} {H A R r T β v l u p q c M : ℝ} {K k : ℕ}

theorem enlarge (hd : ‖w - ⟨H-r,-A⟩‖ ≤ r) (hr : r ≤ R) :
    ‖w - ⟨H-R,-A⟩‖ ≤ R := by
  have he : w - (⟨H-R,-A⟩ : ℂ) = w - ⟨H-r,-A⟩ + ((R-r : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_of_nonneg (sub_nonneg.mpr hr)]
  linarith

theorem fixed_center (hd : ‖w - ⟨H,-A⟩‖ ≤ r) (hr : r ≤ R) :
    ‖w - ⟨H+R-R,-A⟩‖ ≤ R := by
  rw [add_sub_cancel_right]
  exact hd.trans hr

theorem strip_exists {x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hxR : x ≤ R) :
    ∃ k : ℕ, k < K ∧ R*((k:ℝ)/K) ≤ x ∧ x ≤ R*(((k:ℝ)+1)/K) := by
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  by_cases he : x = R
  · refine ⟨K-1,by omega,?_,?_⟩
    · rw [Nat.cast_sub hK, Nat.cast_one,he]
      apply mul_le_of_le_one_right (hx.trans hxR)
      rw [div_le_iff₀ hK']
      linarith
    · rw [Nat.cast_sub hK, Nat.cast_one,he,sub_add_cancel,div_self hK'.ne',mul_one]
  have hR : 0 < R := hx.trans_lt (lt_of_le_of_ne hxR he)
  let k := ⌊x * K / R⌋₊
  have hlo : (k:ℝ) ≤ x * K / R := Nat.floor_le (by positivity)
  have hhi : x * K / R < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : (k:ℝ) < K := by
    refine hlo.trans_lt ?_
    rw [div_lt_iff₀ hR, mul_comm (K:ℝ)]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hxR he) hK'
  refine ⟨k,by exact_mod_cast hlt,?_,?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hK', mul_comm R]
    exact (le_div_iff₀ hR).mp hlo
  · rw [← mul_div_assoc, le_div_iff₀ hK', mul_comm R]
    exact ((div_lt_iff₀ hR).mp hhi).le

theorem horizontal {t : ℝ} (hd : ‖w - ⟨H-R,-A⟩‖ ≤ R)
    (ht : 0 ≤ t) (hlo : R*t ≤ |w.im+A|)
    (hT : 0 ≤ T) (hT' : 1-t^2 ≤ T^2) :
    |w.re-(H-R)| ≤ R*T := by
  have hR := (norm_nonneg _).trans hd
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sub_neg_eq_add] at hs
  have hlow := pow_le_pow_left₀ (mul_nonneg hR ht) hlo 2
  rw [sq_abs,mul_pow] at hlow
  apply le_of_sq_le_sq _ (mul_nonneg hR hT)
  rw [sq_abs,mul_pow]
  linarith only [hs,hlow,mul_le_mul_of_nonneg_left hT' (sq_nonneg R)]

theorem disk (he : Complex.exp w = z) (hM : ‖z‖ ≤ M)
    (hd : ‖w - ⟨H-R,-A⟩‖ ≤ R)
    (hl : l ≤ H) (hu : H ≤ u) (hp : p ≤ A) (hq : A ≤ q) (hK : 0 < K)
    (hstrip : ∀ k : ℕ, k < K → ∃ T c : ℝ, 0 ≤ T ∧ 1-((k:ℝ)/K)^2 ≤ T^2 ∧
      Cosine (angle β p q + R*(((k:ℝ)+1)/K)) c ∧
      v ≤ if 0 ≤ c then c*Real.exp (l-R*(1+T)) else c*min M (Real.exp (u-R*(1-T)))) :
    v ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  have him := (Complex.abs_im_le_norm _).trans hd
  rw [Complex.sub_im,sub_neg_eq_add] at him
  obtain ⟨k,hk,hlo,hhi⟩ := strip_exists hK (abs_nonneg _) him
  obtain ⟨T,c,hT,hT',hc,hv⟩ := hstrip k hk
  have hhor := abs_le.mp (horizontal hd (by positivity) hlo hT hT')
  apply from_log he _ _ _ hv
  · exact Real.exp_le_exp.mpr (by linarith only [hl,hhor.1])
  · rw [← he,Complex.norm_exp] at hM
    exact le_min hM (Real.exp_le_exp.mpr (by linarith only [hu,hhor.2]))
  · apply hc
    rw [show β + w.im = β-A + (w.im+A) by ring]
    exact (abs_add_le _ _).trans (add_le_add (angle_le hp hq β) hhi)

end
end Borcea.Projection
