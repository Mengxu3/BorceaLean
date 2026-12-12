import Borcea.FarOriginFinite

/-!
# Sound bounds on a box of radii, separators and unused budgets

Every bound is expressed in terms of the enclosing endpoints. The
integer p in the squared mass estimate may be selected at those
endpoints without any assertion that the floor stays constant.
-/

namespace Borcea.Far
noncomputable section

/-- Maximum of the error quadratic on an interval ending at B. -/
theorem quadratic_cap {V B A c ω : ℝ} (hV : V ≤ B) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hw : 0 < ω) :
    let t := if c = 0 then B else min B (A*ω^2/(2*c))
    V*(A-c*V/ω^2)/2 ≤ t*(A-c*t/ω^2)/2 := by
  by_cases hz : c = 0
  · simp only [hz,zero_mul,zero_div,sub_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV ha) (by norm_num)
  have hp := lt_of_le_of_ne hc (Ne.symm hz)
  simp only [if_neg hz]
  rcases le_total B (A*ω^2/(2*c)) with h | h
  · rw [min_eq_left h]
    rw [le_div_iff₀ (by positivity)] at h
    have hh : 0 ≤ A*ω^2-c*(B+V) := by nlinarith
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hV) hh]
  · rw [min_eq_right h]
    field_simp
    linarith only [sq_nonneg (A*ω^2-2*c*V)]

namespace FiniteSplit
variable {m k h : ℕ} (d : FiniteSplit m k h) {A B t y : ℝ}

theorem Q_box (ha : 0 < A) (ht : 0 < t) (ha' : A ≤ d.a) (ht' : t ≤ d.T) (hy : d.U ≤ y) :
    d.Q ≤ max (y/A) (if A ≤ y then 1/2+(y^2-A^2)/(2*t^2) else 0) := by
  have h₁ := (div_le_div_of_nonneg_right hy d.a_nonneg).trans
    (div_le_div_of_nonneg_left (d.U_nonneg.trans hy) ha ha')
  unfold Q
  split_ifs with ha₁ ha₂ ha₃
  · exact le_max_of_le_left h₁
  · exact le_max_of_le_left h₁
  · have he := le_of_not_gt ha₁
    refine max_le_max h₁ (add_le_add le_rfl ?_)
    apply le_trans (div_le_div_of_nonneg_left
      (sub_nonneg.mpr (pow_le_pow_left₀ d.a_nonneg he 2)) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2) zero_le_two))
    exact div_le_div_of_nonneg_right
      (sub_le_sub (pow_le_pow_left₀ d.U_nonneg hy 2) (pow_le_pow_left₀ ha.le ha' 2))
      (by positivity)
  · linarith

theorem ω_box (ht : 0 < t) (ht' : t ≤ d.T) (hy : d.U ≤ y) : d.ω ≤ y/t :=
  (div_le_div_of_nonneg_right hy d.T_pos.le).trans
    (div_le_div_of_nonneg_left (d.U_nonneg.trans hy) ht ht')

theorem delta_box (ha : 0 < A) (ht : 0 < t) (ha' : A ≤ d.a) (ht' : t ≤ d.T) (hy : d.U ≤ y) :
    let r := y/t/(h:ℝ)
    let Q := max (y/A) (if A ≤ y then 1/2+(y^2-A^2)/(2*t^2) else 0)
    1-min r (Q/h) ≤ ‖1-d.ξ‖ ∧ ‖1-d.ξ‖ ≤ 1+r := by
  intro r Q
  have hu : d.ρ ≤ r := div_le_div_of_nonneg_right (d.ω_box ht ht' hy) (Nat.cast_nonneg h)
  refine ⟨le_trans ?_ d.delta_refined, d.delta_upper.trans (add_le_add le_rfl hu)⟩
  exact sub_le_sub_left (min_le_min hu
    (div_le_div_of_nonneg_right (d.Q_box ha ht ha' ht' hy) (Nat.cast_nonneg h))) _

theorem V_box (ht : 0 < t) (hb : d.a ≤ B) (ht' : t ≤ d.T) (hy : d.U ≤ y)
    {lo hi : ℝ} (hl : lo ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ hi) (p : ℕ) :
    let σ := 1+B/t
    d.V ≤ (p:ℝ)*σ^2+(y/t-p*σ)^2 - (h:ℝ)*(max 0 (max (lo-1) (1-hi)))^2 := by
  intro S
  have hs : d.σ ≤ S := add_le_add le_rfl
    ((div_le_div_of_nonneg_right hb d.T_pos.le).trans
      (div_le_div_of_nonneg_left (d.a_nonneg.trans hb) ht ht'))
  have hp : 0 ≤ d.σ := add_nonneg zero_le_one (div_nonneg d.a_nonneg d.T_pos.le)
  have hv := capped_mass Finset.univ (fun i => ‖d.x i‖) (hp.trans hs) (fun _ => norm_nonneg _)
    (fun i => (d.x_cap i).trans hs) (d.sum_x.trans (d.ω_box ht ht' hy)) p
  have ha := norm_sub_norm_le (1:ℂ) d.ξ
  have hc := norm_sub_le (1:ℂ) d.ξ
  rw [norm_one] at ha hc
  have hx : max 0 (max (lo-1) (1-hi)) ≤ ‖d.ξ‖ :=
    max_le (norm_nonneg _) (max_le (by linarith) (by linarith))
  change variance d.x d.ξ ≤ _
  rw [variance_eq d.x_center]
  exact sub_le_sub hv (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_left _ _) hx _) (Nat.cast_nonneg h))

end FiniteSplit
end
end Borcea.Far
