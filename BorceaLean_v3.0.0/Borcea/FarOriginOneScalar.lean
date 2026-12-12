import Borcea.FarOriginBound
import Borcea.FarFiniteBounds

/-! Rank one in §4. A direct integral comparison suffices for m ≥ 8.
The two cubic scalar bounds touch at r = 1/6. -/
namespace Borcea.Far
noncomputable section

private theorem one_cubic {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 1/3) :
    let x := max (1/2) (3*r)
    1/200 ≤ (1-r)^2*(7/8*x + r/8) - r*(1-r) - (1-21/8*r)*r*(2-r) := by
  intro x
  rcases le_total r (1/6) with h | h
  · have he : x = 1/2 := max_eq_left (by linarith)
    rw [he]
    linarith only [h,sq_nonneg (1/6-r),pow_nonneg (sub_nonneg.mpr h) 3]
  · have he : x = 3*r := max_eq_right (by linarith)
    rw [he]
    linarith only [h,sq_nonneg (r-1/6),pow_nonneg (sub_nonneg.mpr h) 3]

private theorem one_low {r c : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/3) (hc : 7/8 ≤ c) :
    (1-r)^2/200 ≤
      (1-r)^2*(c * max (1/2) (3*r) + (1-c)*r) - r*(1-r) - (1-3*c*r)*r*(2-r) := by
  have hx : r ≤ max (1/2) (3*r) := by linarith [le_max_right (1/2) (3*r)]
  have ha := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (sq_nonneg (1-r))
    (sub_nonneg.mpr hx))
  have hb := mul_nonneg (sub_nonneg.mpr hc)
    (mul_nonneg (sq_nonneg r) (show 0 ≤ 2-r by linarith))
  have he : (1-r)^2 ≤ 1 := by nlinarith
  linarith only [one_cubic hr hu, ha,hb,he]

theorem one_scalar {m U r : ℝ} (hm : 8 ≤ m) (hr : 0 ≤ r) (hu : r ≤ 1/3)
    (hv : 3*r*(m-1) ≤ U) :
    1/200 + (r/(1-r) + (m-U)/m * (((1-r)⁻¹)^2-1) - r/m) ≤
      max ((m-1)/2) U/m := by
  have hp : 0 < m := by linarith
  have hd : 0 < 1-r := by linarith
  have hc : 7/8 ≤ (m-1)/m := by rw [le_div_iff₀ hp]; linarith
  have hl := one_low hr hu hc
  have he : (m-1)*max (1/2) (3*r) ≤ max ((m-1)/2) U := by
    rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ m-1)]
    exact max_le_max (by linarith) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg (1-r))
  have h₂ := mul_le_mul_of_nonneg_right hv (mul_nonneg hr (show 0 ≤ 2-r by linarith))
  field_simp at hl ⊢
  rw [mul_comm r (3:ℝ)] at hl
  linarith only [hl,h₁,h₂]

variable {m h : ℕ}

theorem farM_eight (hm : 8 ≤ m) : farM m (outerCut m) < 1/200 := by
  have hn : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have he : 4 ≤ outerCut m ∧ outerCut m ≤ (m:ℝ)+1 := by
    unfold outerCut
    split_ifs <;> try omega
    all_goals constructor <;> try linarith
    all_goals
      have ht : 29 ≤ (m:ℝ) := by exact_mod_cast (show 29 ≤ m by omega)
      linarith
  let a := outerCut m
  obtain ⟨hl,hu⟩ : 4 ≤ a ∧ a ≤ (m:ℝ)+1 := he
  have hx : 4 ≤ ⌊(m:ℝ)*(a-2)/(a-1)⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith : 0 < a-1)]
    push_cast
    nlinarith
  have hv : (4:ℝ)^4 ≤ a^⌊(m:ℝ)*(a-2)/(a-1)⌋₊ :=
    (pow_le_pow_left₀ (by norm_num) hl 4).trans
      (pow_le_pow_right₀ (by linarith) hx)
  change (a^⌊(m:ℝ)*(a-2)/(a-1)⌋₊)⁻¹ * ((((m:ℝ)+1)-a)/m)^m < _
  have hh : (((m:ℝ)+1)-a)/m ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have h₀ : 0 < a := by linarith
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (div_nonneg (by linarith) hp.le) hh)).trans_lt ?_
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (lt_of_lt_of_le (by norm_num) hv)

namespace FiniteSplit
variable (d : FiniteSplit m 1 h)

theorem rho_three (ht : 3 ≤ d.T) : 3*d.ρ*((m:ℝ)-1) ≤ d.U ∧ d.ρ ≤ 1/3 := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by have := d.h_three; omega)
  have he : (m:ℝ)-1 = h := by linarith [show (1:ℝ)+h = m by simpa using d.size_real]
  have hu : 3*d.ρ*(h:ℝ) ≤ d.U := by
    rw [mul_assoc,ρ,div_mul_cancel₀ _ hp.ne',ω,← mul_div_assoc,div_le_iff₀ d.T_pos]
    linarith only [mul_le_mul_of_nonneg_left ht d.U_nonneg]
  rw [he]
  exact ⟨hu,by nlinarith [d.U_le]⟩

end FiniteSplit
end
end Borcea.Far
