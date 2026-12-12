import Borcea.FarPairBounds
import Mathlib.Analysis.Convex.Mul

/-!
# Pair-sensitive interpolation error in finite degrees

The chord is applied to the whole power before its binomial expansion.
Its two endpoints are precisely the profiles used for c_r and e_r.
Keeping the exact sum of moduli in each pair weight allows any larger
budget ω in the final estimate.
-/
namespace Borcea.Far
open Finset
noncomputable section
variable {h : ℕ} {x : Fin h → ℂ} {ξ : ℂ} {t θ ω Ω : ℝ}

def profile (h : ℕ) (ω t θ d : ℝ) :=
  (1-t + t*(ω/((h:ℝ)-2)) * (((h:ℝ)-2)/h*(1-θ)+θ*d))^(h-2)

def mix (q a b : ℝ) := (1-q)*a+q*b

private theorem chord {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (r : ℕ) :
    (mix q a b)^r ≤ mix q (a^r) (b^r) := by
  simpa only [mix, smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) r).2
    (show a ∈ Set.Ici 0 from ha) (show b ∈ Set.Ici 0 from hb)
    (sub_nonneg.mpr hq') hq (by ring)

private theorem pair_ge {i j : Fin h} (hij : i ≠ j) (x : Fin h → ℂ) :
    ‖x i‖+‖x j‖ ≤ ∑ k, ‖x k‖ := by
  have hj : j ∈ univ.erase i := by simp [Ne.symm hij]
  have he := single_le_sum (s := univ.erase i) (f := fun k => ‖x k‖) (fun _ _ => norm_nonneg _) hj
  linarith only [he, sum_erase_add univ (fun k => ‖x k‖) (mem_univ i)]

private theorem cost_major (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 3 ≤ h)
    (ho : Ω = ∑ i, ‖x i‖) (hp : 0 < Ω) (hs : Ω ≤ ω)
    (ha : 0 ≤ θ) (hb : θ ≤ 1) {i j : Fin h} (hij : i ≠ j) :
    pairCost x ξ θ i j ≤
      ω*(((h:ℝ)-2)/h*(1-θ)+θ*(1-(‖x i‖+‖x j‖)/Ω)) := by
  have hn : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < (h:ℝ) := by linarith
  have h₁ : (h:ℝ)*‖ξ‖ ≤ Ω := by
    have he := norm_sum_le univ x
    rwa [hc,norm_mul,Complex.norm_natCast,← ho] at he
  have h₂ : (‖x i‖+‖x j‖)/Ω ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul,ho]
    exact pair_ge hij x
  have h₃ := mul_le_mul_of_nonneg_left (le_div_iff₀ hr |>.mpr (show ‖ξ‖*(h:ℝ) ≤ ω by rw [mul_comm]; exact h₁.trans hs))
    (mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (h:ℝ)-2 by linarith))
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h₂)) ha
  have h₅ : Ω*(1-(‖x i‖+‖x j‖)/Ω) = Ω-‖x i‖-‖x j‖ := by field_simp; ring
  rw [h₅] at h₄
  unfold pairCost
  rw [← ho]
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₃,h₄]

theorem omitted_chord (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 3 ≤ h)
    (ho : Ω = ∑ i, ‖x i‖) (hp : 0 < Ω) (hs : Ω ≤ ω)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) {i j : Fin h} (hij : i ≠ j) :
    ‖omitted x ξ t θ i j‖ ≤ mix ((‖x i‖+‖x j‖)/Ω)
      (profile h ω t θ 1) (profile h ω t θ 0) := by
  let q := (‖x i‖+‖x j‖)/Ω
  let a (d : ℝ) := 1-t + t*(ω/((h:ℝ)-2))*(((h:ℝ)-2)/h*(1-θ)+θ*d)
  have hn : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < (h:ℝ)-2 := by linarith
  have hw := hp.trans_le hs
  have ht₀ := sub_nonneg.mpr ht'
  have hb₀ := sub_nonneg.mpr hb
  have hq : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ hp,one_mul,ho]
    exact pair_ge hij x
  have hcost : 0 ≤ pairCost x ξ θ i j := by
    unfold pairCost
    have h₀ : 0 ≤ (∑ k, ‖x k‖)-‖x i‖-‖x j‖ := by linarith [pair_ge hij x]
    positivity
  refine (omitted_power x ξ hh ht ht' ha hb hij).trans ?_
  apply le_trans _ (chord (a := a 1) (b := a 0) (by unfold a; positivity) (by unfold a; positivity)
    (show 0 ≤ q by unfold q; positivity) hq (h-2))
  apply pow_le_pow_left₀ (by positivity)
  have he := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_major hc hh ho hp hs ha hb hij) ht) hr.le
  refine (add_le_add le_rfl he).trans_eq ?_
  unfold a mix q
  ring

private theorem profile_order (hh : 3 ≤ h) (hw : 0 ≤ ω)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) :
    profile h ω t θ 0 ≤ profile h ω t θ 1 := by
  have hn : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < (h:ℝ)-2 := by linarith
  have ht₀ := sub_nonneg.mpr ht'
  have hb₀ := sub_nonneg.mpr hb
  unfold profile
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem pair_average (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 0 < h)
    (ho : Ω = ∑ i, ‖x i‖) (hp : 0 < Ω) (hs : Ω ≤ ω)
    {A B : ℝ} (hB : B ≤ A) :
    (∑ i, ∑ j, ‖x i-x j‖^2 * mix ((‖x i‖+‖x j‖)/Ω) A B) ≤
      2*(h:ℝ)*variance x ξ * mix (1/(h:ℝ)+variance x ξ/ω^2) A B := by
  have hn := variance_nonneg x ξ
  have hp' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1/(h:ℝ)))
      (div_le_div_of_nonneg_left hn (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hs 2)))
    (show 0 ≤ 2*(h:ℝ)*variance x ξ by positivity)
  have he := mul_le_mul_of_nonneg_right (hp'.trans (weighted_pairs hc hh ho hp)) (sub_nonneg.mpr hB)
  have hr (w q : ℝ) : w*mix q A B = w*A-(w*q)*(A-B) := by unfold mix; ring
  simp_rw [hr,sum_sub_distrib,← sum_mul,pair_sum hc]
  exact sub_le_sub_left he _

theorem pairDerivative_chord (hc : ∑ i, x i = (h:ℂ)*ξ) (hh : 3 ≤ h)
    (hs : ∑ i, ‖x i‖ ≤ ω) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ 1) :
    ‖pairDerivative x ξ t θ‖ ≤ θ*t^2*variance x ξ *
      mix (1/(h:ℝ)+variance x ξ/ω^2) (profile h ω t θ 1) (profile h ω t θ 0) := by
  let Ω := ∑ i, ‖x i‖
  have hh' : 0 < h := by omega
  have hp : 0 ≤ Ω := by unfold Ω; positivity
  rcases hp.eq_or_lt with he | he
  · have hv : variance x ξ = 0 := le_antisymm
      ((variance_bound hc he.ge).trans (by norm_num)) (variance_nonneg _ _)
    have hf (i j : Fin h) : x i-x j = 0 := by
      have hz (i : Fin h) : x i = 0 := norm_eq_zero.mp (le_antisymm
        ((single_le_sum (s := univ) (f := fun k => ‖x k‖) (fun _ _ => norm_nonneg _)
          (mem_univ i)).trans he.ge) (norm_nonneg _))
      rw [hz,hz,sub_zero]
    simp [pairDerivative,hv,hf]
  let A := profile h ω t θ 1
  let B := profile h ω t θ 0
  have hB : B ≤ A := profile_order hh (he.trans_le hs).le ht ht' ha hb
  have hj : ‖∑ i, ∑ j, (x i-x j)^2*omitted x ξ t θ i j‖ ≤
      2*(h:ℝ)*variance x ξ * mix (1/(h:ℝ)+variance x ξ/ω^2) A B := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (pair_average hc hh' rfl he hs hB))
    refine sum_le_sum (fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    by_cases hij : i = j
    · simp [hij]
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (omitted_chord hc hh rfl he hs ht ht' ha hb hij) (sq_nonneg _)
  rw [pairDerivative,norm_mul,norm_div,norm_mul,norm_mul,norm_neg,norm_pow,
    Complex.norm_of_nonneg ht,Complex.norm_of_nonneg ha,Complex.norm_natCast,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ θ*t^2/(2*(h:ℝ)))).trans_eq ?_
  unfold A B
  field_simp
end
end Borcea.Far
