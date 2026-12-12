import Borcea.MeanCoeffSmall
import Borcea.TailCoeffBounds

/-!
# Lower bounds for the constant in degrees four, five and six
-/
namespace Borcea.Offset
open Real Polynomial Finset
noncomputable section
variable {m : ℕ}

private theorem small_prices {s : ℝ} (hs : 0 ≤ s) (hl : 3 ≤ m) (hu : m ≤ 5)
    (f : ℕ → ℝ) (hf : ∀ j, 3 ≤ j → j ≤ m →
      (f j)^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*s)^j) :
    ∑ j ∈ Icc 3 m, f j ≤
      (if m = 3 then 1 else if m = 4 then 58/100 else 354/1000)*s*√s +
      (if m = 3 then 0 else if m = 4 then s^2 else (9/16)*s^2 + s^2*√s) := by
  have h₃ : f 3 ≤
      (if m = 3 then 1 else if m = 4 then 58/100 else 354/1000)*s*√s := by
    have h := hf 3 le_rfl hl
    refine le_of_sq_le_sq (h.trans ?_) (by split_ifs <;> positivity)
    · rw [mul_pow _ _ 2,mul_pow _ _ 2,Real.sq_sqrt hs]
      interval_cases m <;> norm_num <;> linarith only [show 0 ≤ s^3 by positivity]
  have h₄ (hm : 4 ≤ m) : f 4 ≤ if m = 4 then s^2 else (9/16)*s^2 := by
    have h := hf 4 (by decide) hm
    refine le_of_sq_le_sq (h.trans ?_) (by split_ifs <;> positivity)
    · interval_cases m <;> norm_num <;> linarith only [show 0 ≤ s^4 by positivity]
  have h₅ (hm : 5 ≤ m) : f 5 ≤ s^2*√s := by
    have h := hf 5 (by decide) hm
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    rw [mul_pow _ _ 2,Real.sq_sqrt hs]
    interval_cases m
    norm_num
    exact le_of_eq (by ring)
  interval_cases m
  · rw [show Icc 3 3 = ({3}:Finset ℕ) by decide, Finset.sum_singleton,if_pos rfl,if_pos rfl,add_zero]
    exact h₃
  · have he := h₄ le_rfl
    rw [show Icc 3 4 = ({3,4}:Finset ℕ) by decide, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact add_le_add h₃ he
  · have he := h₄ (by decide)
    have hh := h₅ le_rfl
    rw [show Icc 3 5 = ({3,4,5}:Finset ℕ) by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    exact add_le_add h₃ (add_le_add he hh)

private theorem small_tail (d : Offset m) (hl : 3 ≤ m) (hu : m ≤ 5) :
    2*(1/d.R-1)^2 + TailCoeff.tail d.ε ≤ smallE m d.R := by
  let s := (1-d.R^2)/d.R^2
  have h : 0 < d.R := d.posR
  have he : d.energy ≤ s := by
    unfold s
    rw [le_div_iff₀ (by positivity)]
    linarith only [d.energy_bound (by omega)]
  have hs : 0 ≤ s := d.energy_nonneg.trans he
  have ht : ∑ i, ‖d.ε i‖^2 ≤ (m:ℝ)*s :=
    (d.energy_eq (by omega)).trans_le (mul_le_mul_of_nonneg_left he (by positivity))
  unfold smallE
  rw [add_assoc]
  refine add_le_add le_rfl (small_prices hs hl hu _ ?_)
  intro j hj hm
  exact TailCoeff.schoenberg_coeff (by omega) hm (by omega) d.ε d.centered ht

private theorem small_mass (d : Offset m) (hl : 3 ≤ m) :
    d.mass ≤ d.R - ((1-d.R^2)/d.R^2 - d.energy) / ((m:ℝ)-1) := by
  let s := (1-d.R^2)/d.R^2
  have h : 0 < d.R := d.posR
  have hp : (3:ℝ) ≤ m := by exact_mod_cast hl
  have he : d.energy ≤ s := by
    unfold s
    rw [le_div_iff₀ (by positivity)]
    linarith only [d.energy_bound (by omega)]
  have hx : 1/((m:ℝ)-1) ≤ d.R^3 := by
    have ht : 1/((m:ℝ)-1) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by linarith : 0 < (m:ℝ)-1) (by norm_num : (0:ℝ) < 2)]
      linarith
    exact ht.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) d.lower 3))
  have ha := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he)
  rw [← mul_div_assoc, mul_one] at ha
  have hid : (s-d.energy)*d.R^3 = d.R - d.R*(d.R^2*(1+d.energy)) := by
    unfold s
    field_simp
    ring
  rw [hid] at ha
  exact (d.mass_linear (by omega)).trans (le_sub_comm.mp ha)

theorem small_base (d : Offset m) (hl : 3 ≤ m) (hu : m ≤ 5) :
    1-smallE m d.R+d.energy/((m:ℝ)-1) ≤ ‖d.P.eval 0‖ ∧
    1-d.R-smallE m d.R+((1-d.R^2)/d.R^2)/((m:ℝ)-1) ≤ ‖d.P.eval 0‖ - d.mass := by
  have ha := d.small_tail hl hu
  have hb := d.constant_lower (by omega) (le_refl (TailCoeff.tail d.ε))
  have h : 1-smallE m d.R+d.energy/((m:ℝ)-1) ≤ ‖d.P.eval 0‖ := by
    apply le_trans _ hb
    have hh := le_max_right (-(d.energy/((m:ℝ)-1))) (d.energy/((m:ℝ)-1)-2*(1/d.R-1)^2)
    linarith only [hh,ha]
  have hd := d.small_mass hl
  rw [sub_div] at hd
  exact ⟨h,by linarith only [hd,h]⟩

end
end Borcea.Offset
