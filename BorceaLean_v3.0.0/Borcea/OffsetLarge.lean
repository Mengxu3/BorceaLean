import Borcea.OffsetPowers
import Borcea.MeanRadiusRec

/-!
# The two mean-radius comparisons from degree 17 onward

Three applications of the same recurrence suffice at the smaller
radius. This avoids a separate enclosure of the integral at m = 16.
-/
open Real
namespace Borcea
noncomputable section

private theorem H_step {m : ℕ} {l a t B : ℝ}
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hu : l ≤ 19/100)
    (hb : 0 ≤ B) (hh : meanH m l a ≤ B)
    (ht : ((m:ℝ)+2)/((m:ℝ)+1)*(19/100) ≤ t) :
    meanH (m+2) l a ≤ (l+a)^(((m:ℝ)+2)/2) + t*B := by
  rw [meanH_rec m hl ha]
  have h := (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ ((m:ℝ)+2)/((m:ℝ)+1))).trans ht
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (mul_le_mul_of_nonneg_right h hb))

private theorem H_two {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hu : l ≤ 19/100)
    (hx : l+a ≤ 1) (m : ℕ) : meanH m l a ≤ 2 := by
  have hs (k : ℕ) (he : meanH k l a ≤ 2) : meanH (k+2) l a ≤ 2 := by
    have hh := H_step hl ha hu (by norm_num) he (t := 38/100) (by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith only [hh, Real.rpow_le_one (add_nonneg hl ha) hx
      (show 0 ≤ ((k:ℝ)+2)/2 by positivity)]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hh := meanH_odd 0 hl ha (show (0:ℝ) < 1 by norm_num)
    norm_num only [Nat.cast_zero, zero_add, meanH_zero] at hh
    linarith only [hh,hs 0 (by simp)]
  | more k ih _ => exact hs k ih

private theorem H_cut {m : ℕ} {l a B : ℝ} (hm : 12 ≤ m)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hu : l ≤ 19/100)
    (hb : 0 ≤ B) (hh : meanH (m-2) l a ≤ B) :
    meanH m l a ≤ (l+a)^((m:ℝ)/2) + 21/100*B := by
  have hp : (10:ℝ) ≤ ↑(m-2) := by exact_mod_cast (show 10 ≤ m-2 by omega)
  have h := H_step hl ha hu hb hh (t := 21/100) (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith)
  rw [show (↑(m-2:ℕ):ℝ)+2 = m by exact_mod_cast (show m-2+2=m by omega),
    show m-2+2=m by omega] at h
  exact h

private theorem lower_step {m : ℕ} {x L : ℝ} (hm : 2 ≤ m) (hx : 3/4 ≤ x)
    (he : x^((m:ℝ)/2) ≤ L) : x^((↑(m-2:ℕ):ℝ)/2) ≤ L*(4/3) := by
  have hp : 0 < x := by linarith
  rw [show (m:ℝ)/2 = (↑(m-2:ℕ):ℝ)/2 + 1 by rw [Nat.cast_sub hm]; push_cast; ring,
    Real.rpow_add hp, Real.rpow_one] at he
  linarith only [he, mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hp.le ((↑(m-2:ℕ):ℝ)/2))]

/-- The two strict scalar comparisons for Xi at least 1/2. -/
theorem meanH_large {m : ℕ} (hm : 16 ≤ m) {h l : ℝ}
    (hh : h = 1-1/(2*(m:ℝ))) (hl : l = 1-(81/100)/h) :
    (894/1000)*meanH m l ((894/1000)^2*h) < 93/100 ∧
    (894/1000*(88/100))*meanH m l ((894/1000*(88/100))^2*h) + h^((m:ℝ)/2) < 93/100 := by
  obtain ⟨hh₀,_,hl₀,hl₁,hd,ha₁,ha₂,hb₀,hb₁,hb₂⟩ :=
    OffsetPowers.large_bounds (by exact_mod_cast hm) hh hl
  constructor
  · let a := (894/1000:ℝ)^2*h
    have ha : 0 ≤ a := by unfold a; positivity
    have hs := H_cut (by omega : 12 ≤ m-2) hl₀ ha hl₁ (by norm_num)
      (H_two hl₀ ha hl₁ ha₁ _)
    have he := Real.rpow_le_one (add_nonneg hl₀ ha) ha₁
      (show 0 ≤ ((↑(m-2:ℕ):ℝ)/2) by positivity)
    have hv : meanH (m-2) l a ≤ 142/100 := by linarith only [hs,he]
    have ht := H_cut (by omega : 12 ≤ m) hl₀ ha hl₁ (by norm_num) hv
    change (894/1000)*meanH m l a < _
    change (l+a)^((m:ℝ)/2) ≤ _ at ha₂
    linarith only [ht,ha₂]
  · let b := (894/1000 * (88/100):ℝ)^2*h
    have hb : 0 ≤ b := by unfold b; positivity
    have he := lower_step (by omega : 2 ≤ m) hb₀ hb₂
    have hf := lower_step (by omega : 2 ≤ m-2) hb₀ he
    have hs := H_cut (by omega : 12 ≤ m-2-2) hl₀ hb hl₁ (by norm_num)
      (H_two hl₀ hb hl₁ hb₁ _)
    change (l+b)^((↑(m-2-2:ℕ):ℝ)/2) ≤ _ at hf
    have hv : meanH (m-2-2) l b ≤ 65/100 := by linarith only [hs,hf]
    have ht := H_cut (by omega : 12 ≤ m-2) hl₀ hb hl₁ (by norm_num) hv
    change (l+b)^((↑(m-2:ℕ):ℝ)/2) ≤ _ at he
    have hw : meanH (m-2) l b ≤ 304/1000 := by linarith only [ht,he]
    have hu := H_cut (by omega : 12 ≤ m) hl₀ hb hl₁ (by norm_num) hw
    change (l+b)^((m:ℝ)/2) ≤ _ at hb₂
    change (894/1000*(88/100))*meanH m l b + _ < _
    linarith only [hd,hb₂,hu]

end
end Borcea
