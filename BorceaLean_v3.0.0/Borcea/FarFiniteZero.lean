import Borcea.FarFiniteRanks
import Borcea.FarPairBounds

/-!
# Rank zero by a direct integral estimate

The product of the absolute majorants already gives a sufficient
lower bound. We do not need the connector or root exclusion here.
-/
open MeasureTheory
namespace Borcea.Far
noncomputable section

private theorem product_error {h : ℕ} (s : Finset (Fin h)) (x : Fin h → ℂ)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ‖(∏ i ∈ s, ((c:ℂ) + (t:ℂ)*x i)) - (c:ℂ)^s.card‖ + c^s.card ≤
      ∏ i ∈ s, (c+t*‖x i‖) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    let P := ∏ j ∈ s, ((c:ℂ)+(t:ℂ)*x j)
    have hp : ‖P‖ ≤ ‖P-(c:ℂ)^s.card‖ + c^s.card := by
      have hg := norm_sub_norm_le P ((c:ℂ)^s.card)
      rw [norm_pow,Complex.norm_of_nonneg hc] at hg
      linarith
    have he := norm_add_le ((c:ℂ)*(P-(c:ℂ)^s.card)) ((t:ℂ)*x i*P)
    rw [show (c:ℂ)*(P-(c:ℂ)^s.card)+(t:ℂ)*x i*P =
        ((c:ℂ)+(t:ℂ)*x i)*P - (c:ℂ)^s.card*c by ring, norm_mul, norm_mul,
      norm_mul, Complex.norm_of_nonneg hc, Complex.norm_of_nonneg ht] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ c+t*‖x i‖))
    dsimp [P] at he hp
    linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ t*‖x i‖)]

theorem product_gap {h : ℕ} (x : Fin h → ℂ) {ρ t : ℝ}
    (hr : 0 ≤ ρ) (hx : ∑ i, ‖x i‖ ≤ (h:ℝ)*ρ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ‖(∏ i, (1-(t:ℂ)+(t:ℂ)*x i)) - (1-(t:ℂ))^h‖ ≤ (1-t+t*ρ)^h-(1-t)^h := by
  have hc := sub_nonneg.mpr h1
  have he := product_error Finset.univ x hc ht
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Finset.card_univ,Fintype.card_fin] at he
  rw [le_sub_iff_add_le]
  apply he.trans
  have hv := fixed_bound (u := fun i => (‖x i‖:ℂ)) hr
    (by simpa only [Complex.norm_of_nonneg (norm_nonneg _)] using hx) ht h1
  rw [norm_prod] at hv
  have heq (i) : ‖1-(t:ℂ)+(t:ℂ)*‖x i‖‖ = 1-t+t*‖x i‖ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one] using Complex.norm_of_nonneg (by positivity : 0 ≤ 1-t+t*‖x i‖)
  simp_rw [heq] at hv
  exact hv

theorem linear_integral (m : ℕ) {ρ : ℝ} (hr : ρ < 1) :
    (∫ t in (0:ℝ)..1, (1-t+t*ρ)^m) =
      (1-ρ)⁻¹*((1-ρ^(m+1))/((m:ℝ)+1)) := by
  have h := intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t^m)
    (a := 0) (b := 1) (sub_pos.mpr hr).ne' 1
  rw [integral_pow,smul_eq_mul,mul_zero,sub_zero,one_pow,mul_one,sub_sub_cancel] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  ring

theorem reverse_integral (m : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t)^m) = 1/((m:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m) (a := 0) (b := 1) 1]
  simp [integral_pow]

theorem pure_integral (m : ℕ) :
    (∫ t in (0:ℝ)..1, (1-(t:ℂ))^m) = 1/((m:ℂ)+1) := by
  have h := congrArg Complex.ofReal (reverse_integral m)
  rw [← intervalIntegral.integral_ofReal] at h
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_natCast] using h

theorem farM_le {m : ℕ} (hm : 6 ≤ m) : farM m (outerCut m) ≤ 1/27 := by
  have hn : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have ht : 3 ≤ outerCut m ∧ outerCut m ≤ (m:ℝ)+1 := by
    unfold outerCut
    split_ifs <;> constructor <;> try norm_num
    all_goals try linarith
    all_goals
      have hv : 29 ≤ (m:ℝ) := by exact_mod_cast (show 29 ≤ m by omega)
      linarith
  let a := outerCut m
  obtain ⟨hl,hu⟩ : 3 ≤ a ∧ a ≤ (m:ℝ)+1 := ht
  have h₀ : 0 < a := by linarith
  have he : 3 ≤ ⌊(m:ℝ)*(a-2)/(a-1)⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith : 0 < a-1)]
    push_cast
    nlinarith
  have hv : (3:ℝ)^3 ≤ a^⌊(m:ℝ)*(a-2)/(a-1)⌋₊ :=
    (pow_le_pow_left₀ (by norm_num) hl 3).trans
      (pow_le_pow_right₀ (by linarith) he)
  have hx : (((m:ℝ)+1)-a)/m ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  change farM m a ≤ _
  rw [farM]
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (div_nonneg (by linarith) hp.le) hx)).trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hv)

theorem sep_one {m : ℕ} (hm : 6 ≤ m) : 12/5 ≤ sep m 1 := by
  by_cases h : m ≤ 28
  · interval_cases m <;> norm_num [sep,sepEntry,separators,List.getD]
  · have he : separators m = [375,375,375,375,355,320,260,189,119,102] := by
      unfold separators
      split <;> try omega
      rw [if_neg h]
    norm_num [sep,sepEntry,he,List.getD]

/-- The first rank is eliminated uniformly without subdivision. -/
theorem FiniteSplit.zero_rank {m h : ℕ} (d : FiniteSplit m 0 h)
    (hm : 6 ≤ m) (hlo : d.lo = sep m 1) : farM m (outerCut m) < ‖d.Z‖ := by
  have he : h = m := by simpa using d.size
  subst h
  have ht : 12/5 ≤ d.T := (sep_one hm).trans (hlo.symm.trans_le d.Tlo)
  have hx : ∑ i, ‖d.x i‖ ≤ (m:ℝ)*(5/12) := by
    apply d.sum_x.trans
    rw [FiniteSplit.ω, div_le_iff₀ d.T_pos]
    exact d.U_le.trans (by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)])
  let f := fun t : ℝ => ∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)
  have H : ‖∫ t in (0:ℝ)..1, f t - (1-(t:ℂ))^m‖ ≤
      ∫ t in (0:ℝ)..1, (1-t+t*(5/12))^m-(1-t)^m := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact Filter.Eventually.of_forall (fun t ht => product_gap d.x (by norm_num) hx ht.1.le ht.2)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hf : Continuous f := by unfold f; fun_prop
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), pure_integral,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), linear_integral _ (by norm_num),
    reverse_integral] at H
  have hZ : d.Z = ((m:ℂ)+1)*(∫ t in (0:ℝ)..1, f t) := by
    simp [FiniteSplit.Z,f]
  have hbound : ‖d.Z-1‖ ≤ 5/7 := by
    have hn : (m:ℂ)+1 ≠ 0 := degree_complex_ne_zero m
    have heq : d.Z-1 = ((m:ℂ)+1)*((∫ t in (0:ℝ)..1, f t)-1/((m:ℂ)+1)) := by
      rw [hZ,mul_sub,mul_div_cancel₀ _ hn]
    rw [heq,degree_norm]
    refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (m:ℝ)+1)).trans ?_
    have hv : 0 ≤ (5/12:ℝ)^(m+1) := by positivity
    field_simp
    linarith
  have hv := norm_sub_norm_le (1:ℂ) d.Z
  rw [norm_one,norm_sub_rev] at hv
  linarith only [hv,hbound,farM_le hm]

end
end Borcea.Far
