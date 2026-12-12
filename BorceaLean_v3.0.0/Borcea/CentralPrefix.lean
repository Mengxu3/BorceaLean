import Borcea.CentralPrefixRound
import Borcea.CentralSteps

/-! The recursive list representation encodes both endpoints of
every trapezoid through the preceding and current steps. -/
namespace Borcea.Central.Box
open Set Real MeasureTheory
variable {d : Box} {m : ℕ} {r : Residual m}

private theorem prefix_segment (hd : d.Inside r) {X Y h : ℕ} {e : Rule}
    (hxy : X ≤ Y) (ha : val Y ≤ r.a) (hu : Y ≤ 8000000000) (hh : h ≤ 2000000000)
    (hs : d.stepOK X Y e = true)
    (hi : IntervalIntegrable (integrand r (d.t r) (val h)) volume (val X) (val Y)) :
    (∫ x in val X..val Y, integrand r (d.t r) (val h) x) ≤
      val (trap X Y h (d.K h Y) (rateUp d.M d.N (d.step X Y e))) := by
  have hxy' : val X ≤ val Y := by unfold val;gcongr
  have hb : 0 < d.N := r.positive_degree.trans_le hd.N
  have hR : rate (m:ℝ) (val (d.step X Y e)) ≤ val (rateUp d.M d.N (d.step X Y e)) :=
    rateUp_bound (by exact_mod_cast hd.M) (Or.inr (by exact_mod_cast hd.N)) le_rfl (Or.inl hb)
  let W := val (d.K h Y)*val (rateUp d.M d.N (d.step X Y e))
  have hf (x : ℝ) (hx : x ∈ Icc (val X) (val Y)) :
      integrand r (d.t r) (val h) x ≤ |x-val h| * W :=
    integrand_le r (K_bound hd (vnonneg h) le_rfl hh ((vnonneg _).trans hx.1) hx.2 hu)
      (vnonneg _) ((mul_le_mul_of_nonneg_left
        (step_bound hd hs hx.1 hx.2 (hx.2.trans ha)) (Nat.cast_nonneg m)).trans hR)
  refine le_trans ?_ (trap_round _ _ _ _ _)
  refine le_trans (intervalIntegral.integral_mono_on hxy' hi
    (Continuous.intervalIntegrable (by fun_prop) _ _) hf) ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (abs_trapezoid hxy' _) (mul_nonneg (vnonneg _) (vnonneg _))

private theorem prefix_sum (hd : d.Inside r) {c X h : ℕ} {s : List Step}
    (hc : val c ≤ r.a) (hu : c ≤ 8000000000) (hh : h ≤ 2000000000)
    (ho : d.prefixStepsOK c X s = true) :
    (∫ x in val X..val c, integrand r (d.t r) (val h) x) ≤ val (d.prefixStepsCost h X s) := by
  induction s generalizing X with
  | nil =>
    simp only [prefixStepsOK,beq_iff_eq] at ho
    rw [ho,intervalIntegral.integral_same]
    exact vnonneg _
  | cons u s ih =>
    rcases u with ⟨Y,e⟩
    simp only [prefixStepsOK,Bool.and_eq_true,decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hxy,hyc⟩,he⟩,hs⟩ := ho
    have h₁ : val X ≤ val Y := by unfold val;gcongr
    have h₂ : val Y ≤ val c := by unfold val;gcongr
    by_cases hi : IntervalIntegrable (integrand r (d.t r) (val h)) volume (val X) (val c)
    · have hil : IntervalIntegrable (integrand r (d.t r) (val h)) volume (val X) (val Y) := by
        apply hi.mono_set
        rw [uIcc_of_le h₁,uIcc_of_le (h₁.trans h₂)]
        exact Icc_subset_Icc le_rfl h₂
      have hir : IntervalIntegrable (integrand r (d.t r) (val h)) volume (val Y) (val c) := by
        apply hi.mono_set
        rw [uIcc_of_le h₂,uIcc_of_le (h₁.trans h₂)]
        exact Icc_subset_Icc h₁ le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,prefixStepsCost,vadd]
      exact add_le_add (prefix_segment hd hxy (h₂.trans hc) (hyc.trans hu) hh he hil) (ih hs)
    · rw [intervalIntegral.integral_undef hi]
      exact vnonneg _

theorem prefix_bound (hd : d.Inside r) {c h : ℕ} {s : List Step} {e : Rule}
    (hc : c ≤ d.a) (hu : c ≤ 8000000000) (hh : h ≤ 2000000000)
    (ho : d.prefixOK c e s = true) :
    initial r (d.t r) (val c) (val h) ≤ val (d.prefixCost c h e s) := by
  have ha : val c ≤ r.a := le_trans (by unfold val;gcongr) hd.a
  rw [prefixOK,Bool.and_eq_true] at ho
  have hi := prefix_sum hd ha hu hh ho.2
  rw [show val 0 = 0 by norm_num [val]] at hi
  rw [initial,prefixCost,vadd]
  exact add_le_add (boundary_bound hd hu (step_bound hd ho.1 le_rfl le_rfl ha)) hi

end Borcea.Central.Box
