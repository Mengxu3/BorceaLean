import Borcea.FarPair

/-!
# Uniform interpolation estimates

The bound retaining the two omitted moduli is useful in finite degree.
Dropping this information gives the exponential estimate used for m ≥ 80.
-/
namespace Borcea.Far
open Finset
noncomputable section
variable {h : ℕ} {x : Fin h → ℂ} {ξ : ℂ} {t θ ω : ℝ}

theorem product_amgm {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {p : ℝ} (hp : 0 ≤ p) (hs : (∑ i ∈ s, ‖f i‖) ≤ s.card*p) :
    ‖∏ i ∈ s, f i‖ ≤ p^s.card := by
  rw [norm_prod]
  by_cases he : s.card = 0
  · simp [card_eq_zero.mp he]
  have hn : 0 < (s.card:ℝ) := by positivity
  have hg := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) (fun i => ‖f i‖)
    (by intros; positivity) (by simpa using hn) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at hg
  have ha := (Real.rpow_inv_le_iff_of_pos (by positivity) hp hn).mp
    (hg.trans ((div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hs)))
  simpa only [Real.rpow_natCast] using ha

theorem linear_bound (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : ℂ) :
    ‖a+(t:ℂ)*(b-a)‖ ≤ (1-t)*‖a‖ + t*‖b‖ := by
  rw [show a+(t:ℂ)*(b-a) = ((1-t:ℝ):ℂ)*a+(t:ℂ)*b by push_cast; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht, Complex.norm_of_nonneg (sub_nonneg.mpr ht')]

theorem unit_bound (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℂ) :
    ‖1-(t:ℂ)+(t:ℂ)*z‖ ≤ 1-t + t*‖z‖ := by
  simpa only [show (1:ℂ)+t*(z-1) = 1-(t:ℂ)+(t:ℂ)*z by ring, norm_one, mul_one]
    using linear_bound ht ht' 1 z

theorem fixed_bound {k : ℕ} {u : Fin k → ℂ} {W : ℝ} (hW : 0 ≤ W)
    (hu : ∑ i, ‖u i‖ ≤ (k:ℝ)*W) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖∏ i, (1-(t:ℂ)+(t:ℂ)*u i)‖ ≤ (1-t+t*W)^k := by
  have h0 := sub_nonneg.mpr ht'
  have h₁ := sum_le_sum (s := univ) (fun i _ => unit_bound ht ht' (u i))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum] at h₁
  have he : (∑ i, ‖1-(t:ℂ)+(t:ℂ)*u i‖) ≤ (univ : Finset (Fin k)).card*(1-t+t*W) := by
    rw [card_univ, Fintype.card_fin]
    linarith only [h₁, mul_le_mul_of_nonneg_left hu ht]
  simpa only [card_univ, Fintype.card_fin] using product_amgm univ _ (by positivity) he

theorem factor_bound (x : Fin h → ℂ) (ξ : ℂ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ θ) (hb : θ ≤ 1) (i : Fin h) :
    ‖factor x ξ t θ i‖ ≤ 1-t+t*((1-θ)*‖ξ‖+θ*‖x i‖) :=
  (unit_bound ht ht' _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (linear_bound ha hb _ _) ht))

def pairCost (x : Fin h → ℂ) (ξ : ℂ) (θ : ℝ) (i j : Fin h) : ℝ :=
  (1-θ)*((h:ℝ)-2)*‖ξ‖+θ*((∑ k, ‖x k‖)-‖x i‖-‖x j‖)

private theorem pair_ids {i j : Fin h} (hij : i ≠ j) (x : Fin h → ℂ) :
    ((univ.erase i).erase j).card = h-2 ∧
    (∑ k ∈ (univ.erase i).erase j, ‖x k‖) = (∑ k, ‖x k‖)-‖x i‖-‖x j‖ := by
  have hj : j ∈ univ.erase i := by simp [Ne.symm hij]
  constructor
  · rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  · rw [eq_sub_iff_add_eq, sum_erase_add _ _ hj, eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ i)]

theorem pair_cost_le (hc : ∑ i, x i = (h:ℂ)*ξ) (hs : ∑ i, ‖x i‖ ≤ ω)
    (ha : 0 ≤ θ) (hb : θ ≤ 1) (i j : Fin h) :
    pairCost x ξ θ i j ≤ ω := by
  have he := norm_sum_le univ x
  rw [hc,norm_mul,Complex.norm_natCast] at he
  have hh : ((h:ℝ)-2)*‖ξ‖ ≤ ω := by linarith [norm_nonneg ξ]
  have hm : (∑ k, ‖x k‖)-‖x i‖-‖x j‖ ≤ ω := by linarith [norm_nonneg (x i),norm_nonneg (x j)]
  unfold pairCost
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left hm ha]

private theorem omitted_sum (x : Fin h → ℂ) (ξ : ℂ) (hh : 3 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) {i j : Fin h} (hij : i ≠ j) :
    (∑ k ∈ (univ.erase i).erase j, ‖factor x ξ t θ k‖) ≤
      ((h:ℝ)-2)*(1-t)+t*pairCost x ξ θ i j := by
  obtain ⟨hc,hs⟩ := pair_ids hij x
  have he := sum_le_sum (s := (univ.erase i).erase j) (fun k _ => factor_bound x ξ ht ht' ha hb k)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hs] at he
  simp only [sum_const, nsmul_eq_mul, hc, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat] at he
  unfold pairCost
  linarith only [he]

theorem omitted_power (x : Fin h → ℂ) (ξ : ℂ) (hh : 3 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) {i j : Fin h} (hij : i ≠ j) :
    ‖omitted x ξ t θ i j‖ ≤ (1-t+t*pairCost x ξ θ i j/((h:ℝ)-2))^(h-2) := by
  have hn : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hp : 0 < (h:ℝ)-2 := by linarith
  have hc := (pair_ids hij x).1
  have hb' := omitted_sum x ξ hh ht ht' ha hb hij
  have he : (∑ k ∈ (univ.erase i).erase j, ‖factor x ξ t θ k‖) ≤
      ((univ.erase i).erase j).card * (1-t+t*pairCost x ξ θ i j/((h:ℝ)-2)) := by
    rw [hc, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat]
    apply hb'.trans_eq
    field_simp
  have hs := (show 0 ≤ ∑ k ∈ (univ.erase i).erase j, ‖factor x ξ t θ k‖ by positivity).trans he
  rw [hc, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat] at hs
  exact (product_amgm _ _ (nonneg_of_mul_nonneg_right hs hp) he).trans_eq (by rw [hc])

theorem omitted_exp (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 3 ≤ h) (hs : ∑ i, ‖x i‖ ≤ ω)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) {i j : Fin h} (hij : i ≠ j) :
    ‖omitted x ξ t θ i j‖ ≤ Real.exp (-((h:ℝ)-2-ω)*t) := by
  refine (finite_product_exp12 _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,(pair_ids hij x).1,
    Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat]
  linarith only [omitted_sum x ξ hh ht ht' ha hb hij,
    mul_le_mul_of_nonneg_left (pair_cost_le hc hs ha hb i j) ht]


theorem pairDerivative_le {B : ℝ} (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 0 < h)
    (ht : 0 ≤ t) (ha : 0 ≤ θ)
    (hb : ∀ i j, i ≠ j → ‖omitted x ξ t θ i j‖ ≤ B) :
    ‖pairDerivative x ξ t θ‖ ≤ θ*t^2*variance x ξ * B := by
  have he : ‖∑ i, ∑ j, (x i-x j)^2*omitted x ξ t θ i j‖ ≤
      (2*(h:ℝ)*variance x ξ)*B := by
    rw [← pair_sum hc, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    by_cases hij : i = j
    · simp [hij]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hb i j hij) (sq_nonneg _)
  rw [pairDerivative, norm_mul, norm_div, norm_mul, norm_mul, norm_neg, norm_pow,
    Complex.norm_of_nonneg ht, Complex.norm_of_nonneg ha, Complex.norm_natCast,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ θ*t^2/(2*(h:ℝ)))).trans_eq
  field_simp

/-- Integrating the factor θ in the pair identity costs exactly one half. -/
theorem product_difference (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 0 < h)
    (ht : 0 ≤ t) {B : ℝ}
    (hb : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ i j, i ≠ j → ‖omitted x ξ t θ i j‖ ≤ B) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*x i)) - (1-(t:ℂ)+(t:ℂ)*ξ)^h‖ ≤
      t^2*variance x ξ * B/2 := by
  let F (r : ℝ) := ∏ i, factor x ξ t r i
  let g (r : ℝ) := F r-F 0
  let C := t^2*variance x ξ * B
  have hd (r : ℝ) : HasDerivAt g (pairDerivative x ξ t r) r :=
    (interpolation hc hh t r).sub_const _
  have hd' (r : ℝ) : HasDerivAt (fun s : ℝ => s^2*C/2) (r*C) r := by
    convert (((hasDerivAt_id' r).pow 2).mul_const C).div_const (2:ℝ) using 1
    norm_num
    ring
  have h₀ : ‖g 0‖ ≤ 0^2*C/2 := by simp [g]
  have hineq : ∀ r ∈ Set.Ico (0:ℝ) 1, ‖pairDerivative x ξ t r‖ ≤ r*C := by
    intro r hr
    exact (pairDerivative_le hc hh ht hr.1 (hb r hr.1 hr.2.le)).trans_eq (by unfold C; ring)
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g)
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).hasDerivWithinAt) h₀ hd' hineq
    (x := (1:ℝ)) (by simp)
  simpa [g, F, factor, C] using H

/-- The unbounded-degree comparison in Section 4, prior to integrating
in t. The fixed factors only enter through W. -/
theorem far_error {k : ℕ} {u : Fin k → ℂ} {W : ℝ} (hW : 0 ≤ W)
    (hu : ∑ i, ‖u i‖ ≤ (k:ℝ)*W) (hc : ∑ i, x i = (h:ℂ)*ξ)
    (hh : 3 ≤ h) (hs : ∑ i, ‖x i‖ ≤ ω) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*u i)) *
      ((∏ i, (1-(t:ℂ)+(t:ℂ)*x i)) - (1-(t:ℂ)+(t:ℂ)*ξ)^h)‖ ≤
      (1+t*W)^k * (t^2*ω^2*Real.exp (-((h:ℝ)-2-ω)*t)/2) := by
  rw [norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply (fixed_bound hW hu ht ht').trans
    have ht₀ : 0 ≤ 1-t := by linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · refine (product_difference hc (by omega) ht
        (B := Real.exp (-((h:ℝ)-2-ω)*t))
        (fun _ ha hb _ _ hij => omitted_exp hc hh hs ht ht' ha hb hij)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (variance_bound hc hs) (sq_nonneg _))
      (Real.exp_pos _).le) (by norm_num)

end
end Borcea.Far
