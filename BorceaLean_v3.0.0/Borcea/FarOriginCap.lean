import Borcea.FarPair

/-!
# Concentration of a bounded list and projections of distant factors

The concentration inequality is proved for every nonnegative integer p.
Its sharpest value is obtained for floor (ω / σ). For the projection
bound one can compare each individual slope directly to the slope at U,
avoiding any partition of the distant factors.
-/
open Finset
namespace Borcea.Far
noncomputable section

private theorem cap_sum {ι : Type} (s : Finset ι) (b : ι → ℝ)
    {σ : ℝ} (h₀ : ∀ i, 0 ≤ b i) (hσ : ∀ i, b i ≤ σ) (p : ℕ) :
    (∑ i ∈ s, (b i)^2) ≤ (p:ℝ)*σ^2 + ((∑ i ∈ s, b i)-p*σ)^2 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => rw [sum_empty]; positivity
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    by_cases h : (p:ℝ)*σ ≤ ∑ j ∈ s, b j
    · linarith only [ih p, mul_nonneg (h₀ i) (sub_nonneg.mpr h)]
    obtain ⟨n,rfl⟩ : ∃ n, p = n+1 := by
      by_cases hp : p = 0
      · subst p
        simp only [Nat.cast_zero,zero_mul] at h
        exact (h (sum_nonneg (fun j _ => h₀ j))).elim
      exact ⟨p-1,by omega⟩
    push_cast at h ⊢
    linarith only [ih n, mul_nonneg (sub_nonneg.mpr (hσ i)) (sub_nonneg.mpr (le_of_not_ge h))]

theorem capped_mass {ι : Type} (s : Finset ι) (b : ι → ℝ)
    {σ ω : ℝ} (hs : 0 ≤ σ) (h₀ : ∀ i, 0 ≤ b i) (hσ : ∀ i, b i ≤ σ)
    (hw : ∑ i ∈ s, b i ≤ ω) (p : ℕ) :
    (∑ i ∈ s, (b i)^2) ≤ (p:ℝ)*σ^2 + (ω-p*σ)^2 := by
  rcases le_total ((p:ℝ)*σ) (∑ i ∈ s, b i) with h | h
  · refine (cap_sum s b h₀ hσ p).trans (add_le_add le_rfl ?_)
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hw le_rfl) _
  · have he (i : ι) : (b i)^2 ≤ b i * σ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hσ i) (h₀ i)
    refine (sum_le_sum (fun i _ => he i)).trans ?_
    rw [← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right h hs, sq_nonneg (ω-p*σ)]

private theorem projection_eq {a : ℝ} {w : ℂ} (hd : 0 < ‖(a:ℂ)-w‖) :
    2*(1-(a:ℂ)*((a:ℂ)-w)⁻¹).re = 1+(‖w‖^2-a^2)/‖(a:ℂ)-w‖^2 := by
  let x := 1-(a:ℂ)*((a:ℂ)-w)⁻¹
  have he : ‖1-x‖^2=1+‖x‖^2-2*x.re := by
    simp [←Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have hn : ‖x‖ = ‖w‖/‖(a:ℂ)-w‖ := by
    have h : x = -w/((a:ℂ)-w) := by
      unfold x
      field_simp [norm_pos_iff.mp hd]
      ring
    rw [h,norm_div,norm_neg]
  have hn' : ‖1-x‖^2 = a^2/‖(a:ℂ)-w‖^2 := by
    unfold x
    rw [sub_sub_cancel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      ← div_eq_mul_inv, div_pow,sq_abs]
  rw [hn,hn',div_pow] at he
  rw [sub_div]
  change 2*x.re = _
  linarith only [he]

private theorem projection_small {a T R d : ℝ} (ht : 0 < T) (ha : T ≤ a)
    (hr : 0 ≤ R) (hl : R ≤ a) (hd : T ≤ d) (hu : d ≤ a+R) :
    1+(R^2-a^2)/d^2 ≤ 2*(R/a) := by
  have ha' := ht.trans_le ha
  have hd' := ht.trans_le hd
  have hv : R^2-a^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hr hl _)
  have hx : (R^2-a^2)/d^2 ≤ (R^2-a^2)/(a+R)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hd'.le hu 2) hv
  refine (add_le_add le_rfl hx).trans ?_
  calc
    _ = 2*(R/(a+R)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr ha'
      (le_add_of_nonneg_right hr)) (by norm_num)

theorem projection_bound {a T U Q : ℝ} {w : ℂ}
    (ht : 0 < T) (ha : T ≤ a) (hw : ‖w‖ ≤ U) (hd : T ≤ ‖(a:ℂ)-w‖)
    (h₁ : U/a ≤ Q) (h₂ : a ≤ U → 1/2+(U^2-a^2)/(2*T^2) ≤ Q) :
    U*(1-(a:ℂ)*((a:ℂ)-w)⁻¹).re ≤ ‖w‖ * Q := by
  have hu := (norm_nonneg _).trans hw
  have ha' := ht.trans_le ha
  have hd' := ht.trans_le hd
  have he := projection_eq hd'
  rcases le_total ‖w‖ a with h | h
  · have hg : ‖(a:ℂ)-w‖ ≤ a+‖w‖ := by
      simpa only [Complex.norm_of_nonneg ha'.le] using norm_sub_le (a:ℂ) w
    have hl := projection_small ht ha (norm_nonneg _) h hd hg
    rw [← he] at hl
    calc
      _ ≤ U*(‖w‖/a) := mul_le_mul_of_nonneg_left (by linarith only [hl]) hu
      _ = ‖w‖*(U/a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  · have hk := h₂ (h.trans hw)
    have hl : (1-(a:ℂ)*((a:ℂ)-w)⁻¹).re ≤ 1/2+(‖w‖^2-a^2)/(2*T^2) := by
      have hh := div_le_div_of_nonneg_left
        (sub_nonneg.mpr (pow_le_pow_left₀ ha'.le h 2)) (by positivity)
        (pow_le_pow_left₀ ht.le hd 2)
      rw [div_mul_eq_div_div_swap]
      linarith only [he,hh]
    refine (mul_le_mul_of_nonneg_left hl hu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
    have hh := mul_nonneg (sub_nonneg.mpr hw) (add_nonneg
      (mul_nonneg (norm_nonneg w) hu) (sub_nonneg.mpr (pow_le_pow_left₀ ht.le ha 2)))
    field_simp
    linarith only [hh]

end
end Borcea.Far
