import Borcea.MeanRadius

/-!
# Uniform exponential estimates for the offset polynomial

Both radii use the same factor exp(-2/5). The smaller radius
has an additional geometric factor (81/100)^8.
-/
open Real
namespace Borcea.OffsetPowers
noncomputable section

private theorem exp40 : exp (-(2/5)) ≤ 671/1000 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2/5 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp25 : exp (-(1/4)) ≤ 78/100 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem decay {m y c : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hu : y ≤ 1 - 2*c/m) : y^(m/2) ≤ exp (-c) := by
  have hh : y ≤ exp (-(2*c/m)) :=
    hu.trans (by simpa [sub_eq_add_neg, add_comm] using add_one_le_exp (-(2*c/m)))
  have h := Real.rpow_le_rpow hy hh (show 0 ≤ m/2 by positivity)
  rwa [← exp_mul, show -(2*c/m)*(m/2) = -c by field_simp] at h

theorem large_bounds {m h l : ℝ} (hm : 16 ≤ m)
    (hh : h = 1-1/(2*m)) (hl : l = 1-(81/100)/h) :
    0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ l ∧ l ≤ 19/100 ∧
    h^(m/2) ≤ 78/100 ∧
    l+(894/1000)^2*h ≤ 1 ∧
    (l+(894/1000)^2*h)^(m/2) ≤ 671/1000 ∧
    3/4 ≤ l+(894/1000*(88/100))^2*h ∧
    l+(894/1000*(88/100))^2*h ≤ 1 ∧
    (l+(894/1000*(88/100))^2*h)^(m/2) ≤ 1/8 := by
  have hp : 0 < m := by linarith
  have hh₀ : 31/32 ≤ h := by
    rw [hh]
    linarith [(div_le_iff₀ (show 0 < 2*m by positivity)).mpr (show 1 ≤ 1/32 * (2*m) by linarith)]
  have hp' : 0 < h := by linarith
  have hh₁ : h ≤ 1 := by rw [hh]; exact sub_le_self _ (by positivity)
  have hl₀ : 16/100 ≤ l := by
    rw [hl]
    linarith [(div_le_iff₀ hp').mpr (show 81/100 ≤ 84/100*h by linarith)]
  have hl₁ : l ≤ 19/100 - (81/100)*(1-h) := by
    rw [hl]
    have h₁ : (81/100)*(2-h) ≤ (81/100)/h := by
      rw [le_div_iff₀ hp']
      linarith [sq_nonneg (1-h)]
    linarith
  have hl₂ : l ≤ 19/100 := by linarith
  let a := (894/1000:ℝ)^2
  let b := (894/1000*(88/100):ℝ)^2
  have ha₀ : 0 ≤ l+a*h := by dsimp [a]; linarith
  have hb₀ : 3/4 ≤ l+b*h := by dsimp [b]; linarith
  have ha₁ : l+a*h ≤ 1-2*(2/5)/m := by
    rw [show 2*(2/5)/m = (8/5)*(1-h) by rw [hh]; field_simp; ring]
    dsimp [a]
    linarith
  have hb₁ : (l+b*h)/(81/100) ≤ 1-2*(2/5)/m := by
    rw [show 2*(2/5)/m = (8/5)*(1-h) by rw [hh]; field_simp; ring]
    dsimp [b]
    linarith
  refine ⟨hp'.le,hh₁,by linarith,hl₂,?_,?_,(decay hp ha₀ ha₁).trans exp40,
    hb₀,?_,?_⟩
  · apply le_trans _ exp25
    apply decay hp hp'.le
    rw [hh]
    field_simp
    linarith
  · exact ha₁.trans (sub_le_self _ (by positivity))
  · dsimp [b] at *
    linarith
  · have hb₂ : 0 ≤ l+b*h := le_trans (by norm_num) hb₀
    have he := (decay hp (div_nonneg hb₂ (by norm_num)) hb₁).trans exp40
    rw [Real.div_rpow hb₂ (by norm_num), div_le_iff₀ (by positivity)] at he
    have h₈ := Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 81/100 by norm_num)
      (by norm_num) (show ((8:ℕ):ℝ) ≤ m/2 by norm_num; linarith)
    rw [Real.rpow_natCast] at h₈
    change (l+b*h)^(m/2) ≤ _
    linarith only [he,h₈]

end
end Borcea.OffsetPowers
