import Borcea.Step10

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace Borcea
noncomputable section

/-! Moving endpoint lemma: both conclusions of the manuscript.
Gaussian approximation and moment identities handle the bounded and rapidly oscillating
subcases together. The scaled-tail limit is weaker than the exponential-tail hypothesis.
Second revision based on the Lean 4.24.0 build log; not yet recompiled. -/

theorem arrayF_continuous11 {m : ℕ} (q : Fin m → ℂ) :
    Continuous (arrayF10 q) := by
  unfold arrayF10
  fun_prop

-- Local convergence for general scaling, also usable at Gaussian scale.
theorem scaled_arrayF_limit11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (r : ℕ → ℝ) (α β : ℂ) (C : ℝ) (u : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1)
    (hr : Tendsto r atTop (𝓝 0))
    (hA : Tendsto (fun n => (r n : ℂ) * arrayA10 (q n)) atTop (𝓝 α))
    (hB : Tendsto (fun n => (r n : ℂ)^2 * arrayB10 (q n)) atTop (𝓝 β))
    (hS : ∀ᶠ n in atTop, (r n)^2 * arrayS10 (q n) ≤ C) :
    Tendsto (fun n => arrayF10 (q n) (u*r n)) atTop
      (𝓝 (Complex.exp (-(u:ℂ)*α - (u:ℂ)^2/2*β))) := by
  have hx : Tendsto (fun n => u*r n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).mul hr
  have hsmall : ∀ᶠ n in atTop, |u*r n| ≤ 1/2 := by
    have hab : Tendsto (fun n => |u*r n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using continuous_abs.continuousAt.tendsto.comp hx
    exact (hab.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))).mono
      (fun n hn => hn.le)
  have hrabs : Tendsto (fun n => |r n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using continuous_abs.continuousAt.tendsto.comp hr
  have hR : Tendsto (fun n => arrayR10 (q n) (u*r n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => (2*|u| ^ 3*C)*|r n|) atTop (𝓝 (0:ℝ)) from ?_)
    · filter_upwards [hS, hsmall] with n hn hs
      apply (arrayR_bound10 (q n) _ (hq n) hs).trans
      rw [abs_mul, mul_pow]
      have he : 2 * (|u| ^ 3 * |r n| ^ 3) * arrayS10 (q n) =
          (2*|u| ^ 3*|r n|) * ((r n)^2 * arrayS10 (q n)) := by
        rw [show |r n| ^ 3 = |r n| * (r n)^2 by
          rw [← sq_abs (r n)]; ring]
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*|u| ^ 3*|r n|)).trans_eq (by ring)
    · simpa only [mul_zero] using (tendsto_const_nhds (x := 2*|u| ^ 3*C)).mul hrabs
  have he : Tendsto (fun n => -(u:ℂ)*((r n:ℂ)*arrayA10 (q n)) -
      (u:ℂ)^2/2*((r n:ℂ)^2*arrayB10 (q n)) + arrayR10 (q n) (u*r n)) atTop
      (𝓝 (-(u:ℂ)*α - (u:ℂ)^2/2*β)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.mul hA).sub (tendsto_const_nhds.mul hB)).add hR
  have hE := Complex.continuous_exp.continuousAt.tendsto.comp he
  apply hE.congr'
  filter_upwards [hsmall] with n hn
  change Complex.exp (-(u:ℂ)*((r n:ℂ)*arrayA10 (q n)) -
    (u:ℂ)^2/2*((r n:ℂ)^2*arrayB10 (q n)) + arrayR10 (q n) (u*r n)) =
    arrayF10 (q n) (u*r n)
  rw [arrayF_expansion10 (q n) _ (hq n) hn]
  apply congrArg Complex.exp
  push_cast <;> ring

-- Linear rescaling: u/k, with the quadratic and higher terms vanishing.
theorem linear_arrayF_limit11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (k : ℕ → ℝ) (ℓ : ℂ) (C : ℝ) (u : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1) (hC : 0 ≤ C)
    (hk : Tendsto k atTop atTop)
    (hA : Tendsto (fun n => arrayA10 (q n) / (k n : ℂ)) atTop (𝓝 ℓ))
    (hS : ∀ᶠ n in atTop, arrayS10 (q n) ≤ C*k n) :
    Tendsto (fun n => arrayF10 (q n) (u/k n)) atTop
      (𝓝 (Complex.exp (-(u:ℂ)*ℓ))) := by
  have hi : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hk
  have hk1 : ∀ᶠ n in atTop, 1 ≤ k n := hk.eventually (eventually_ge_atTop 1)
  have hs : ∀ᶠ n in atTop, ((k n)⁻¹)^2 * arrayS10 (q n) ≤ C*(k n)⁻¹ := by
    filter_upwards [hk1, hS] with n hn hsn
    calc
      ((k n)⁻¹)^2 * arrayS10 (q n) ≤ ((k n)⁻¹)^2 * (C*k n) :=
        mul_le_mul_of_nonneg_left hsn (sq_nonneg _)
      _ = _ := by field_simp [show k n ≠ 0 by linarith] <;> ring
  have hB : Tendsto (fun n => (((k n)⁻¹ : ℝ):ℂ)^2 * arrayB10 (q n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => C*(k n)⁻¹) atTop (𝓝 (0:ℝ)) from ?_)
    · filter_upwards [hs] with n hn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact (mul_le_mul_of_nonneg_left (arrayB_norm10 (q n)) (sq_nonneg _)).trans hn
    · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hi
  have hs' : ∀ᶠ n in atTop, ((k n)⁻¹)^2 * arrayS10 (q n) ≤ C := by
    filter_upwards [hs, hk1] with n hn hkn
    apply hn.trans
    have hinv : (k n)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ (show 0 < k n by linarith)).2 (by simpa using hkn)
    simpa using mul_le_mul_of_nonneg_left hinv hC
  have hA' : Tendsto (fun n => (((k n)⁻¹ : ℝ):ℂ) * arrayA10 (q n)) atTop (𝓝 ℓ) := by
    simpa only [Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using hA
  simpa only [← div_eq_mul_inv, mul_zero, sub_zero] using
    scaled_arrayF_limit11 m q (fun n => (k n)⁻¹) ℓ 0 C u hq hi hA' hB hs'

-- Bound on the negative part [-1/k,0] of the moving interval.
theorem arrayF_negative_bound11 {m : ℕ} (q : Fin m → ℂ) (x k M C : ℝ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hk : 2 ≤ k) (hx : -1/k ≤ x) (hx0 : x ≤ 0)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : (arrayA10 q).re ≤ M*k) (hS : arrayS10 q ≤ C*k) :
    ‖arrayF10 q x‖ ≤ Real.exp (M+C) := by
  have hkpos : 0 < k := by linarith
  have hhalf : |x| ≤ 1/2 := by
    rw [abs_of_nonpos hx0]
    have hi : (1:ℝ)/k ≤ 1/2 := (div_le_iff₀ hkpos).2 (by linarith)
    rw [neg_div] at hx
    linarith
  have hax : |x| *k ≤ 1 := by
    rw [abs_of_nonpos hx0]
    apply (le_div_iff₀ hkpos).1
    rw [neg_div] at hx
    linarith
  have hlin : -x*(arrayA10 q).re ≤ M := by
    calc
      -x*(arrayA10 q).re ≤ -x*(M*k) := mul_le_mul_of_nonneg_left hA (by linarith)
      _ = M*(|x| *k) := by rw [abs_of_nonpos hx0]; ring
      _ ≤ M := by simpa using mul_le_mul_of_nonneg_left hax hM
  have hBr : -(arrayB10 q).re ≤ arrayS10 q := by
    calc
      -(arrayB10 q).re ≤ |(arrayB10 q).re| := by
        simpa only [abs_neg] using le_abs_self (-(arrayB10 q).re)
      _ ≤ ‖arrayB10 q‖ := Complex.abs_re_le_norm _
      _ ≤ arrayS10 q := arrayB_norm10 q
  have hquad : -x^2/2*(arrayB10 q).re ≤ x^2/2*arrayS10 q := by
    linarith only [mul_le_mul_of_nonneg_left hBr (show 0 ≤ x^2/2 by positivity)]
  have hsq : x^2/2 + 2*|x| ^ 3 ≤ |x| := by
    have h1 := mul_le_mul_of_nonneg_left hhalf (abs_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg |x|)
    rw [← sq_abs x]
    nlinarith only [h1, h2, abs_nonneg x]
  have hrem : (x^2/2+2*|x| ^ 3)*arrayS10 q ≤ C := by
    calc
      _ ≤ |x| *arrayS10 q := mul_le_mul_of_nonneg_right hsq (arrayS_nonneg10 q)
      _ ≤ |x| *(C*k) := mul_le_mul_of_nonneg_left hS (abs_nonneg _)
      _ = C*(|x| *k) := by ring
      _ ≤ C := by simpa using mul_le_mul_of_nonneg_left hax hC
  apply (arrayF_norm_envelope10 q x hq hhalf).trans
  apply Real.exp_le_exp.mpr
  linarith only [hlin, hquad, hrem]

-- Fixed-domain cutoff integral equals the original scaled local integral.
theorem scaled_cutoff_integral11 {m : ℕ} (q : Fin m → ℂ) (k δ : ℝ)
    (hk : 0 < k) (hδ : 0 < δ) :
    (∫ u in Ioi (-1:ℝ), (Iic (δ*k)).indicator (fun u => arrayF10 q (u/k)) u) =
      (k:ℂ) * ∫ x in (-1/k)..δ, arrayF10 q x := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic (δ*k) ∩ Ioi (-1:ℝ) = Ioc (-1:ℝ) (δ*k) := by
    ext u
    simp [and_comm]
  have hpos : 0 < δ*k := mul_pos hδ hk
  rw [hset, ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ δ*k by linarith),
    intervalIntegral.integral_comp_div _ hk.ne']
  rw [show δ*k/k = δ by field_simp [hk.ne']] <;> (first | rfl | simp [Algebra.smul_def])

-- The first branch of the endpoint lemma, with a fixed small cutoff.
-- The tail hypothesis in the final theorem below removes the cutoff.
set_option maxHeartbeats 1200000 in
theorem linear_local_integral_limit11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (k : ℕ → ℝ) (ℓ : ℂ) (C δ : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1) (hC : 0 ≤ C)
    (hk : Tendsto k atTop atTop) (hℓ : 0 < ℓ.re)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1/2) (hδsmall : 3*C*δ ≤ ℓ.re/2)
    (hA : Tendsto (fun n => arrayA10 (q n) / (k n : ℂ)) atTop (𝓝 ℓ))
    (hS : ∀ᶠ n in atTop, arrayS10 (q n) ≤ C*k n) :
    Tendsto (fun n => (k n:ℂ) * ∫ x in (-1/k n)..δ, arrayF10 (q n) x) atTop
      (𝓝 (Complex.exp ℓ / ℓ)) := by
  let a : ℝ := ℓ.re/2
  let M : ℝ := ℓ.re+1
  let D : ℝ := M+C
  have ha : 0 < a := by dsimp [a]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hD : 0 ≤ D := add_nonneg hM hC
  have hk2 : ∀ᶠ n in atTop, 2 ≤ k n := hk.eventually (eventually_ge_atTop 2)
  have hre : Tendsto (fun n => (arrayA10 (q n) / (k n:ℂ)).re) atTop (𝓝 ℓ.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hA
  have hlow : ∀ᶠ n in atTop, a*k n ≤ (arrayA10 (q n)).re := by
    filter_upwards [hk2, hre.eventually (eventually_gt_nhds (show a < ℓ.re by dsimp [a]; linarith))] with n hn hh
    rw [Complex.div_ofReal_re] at hh
    exact (le_div_iff₀ (show 0 < k n by linarith)).mp hh.le
  have hupp : ∀ᶠ n in atTop, (arrayA10 (q n)).re ≤ M*k n := by
    filter_upwards [hk2, hre.eventually (eventually_lt_nhds (show ℓ.re < M by dsimp [M]; linarith))] with n hn hh
    rw [Complex.div_ofReal_re] at hh
    exact (div_le_iff₀ (show 0 < k n by linarith)).mp hh.le
  let μ : Measure ℝ := volume.restrict (Ioi (-1:ℝ))
  let G : ℕ → ℝ → ℂ := fun n => (Iic (δ*k n)).indicator (fun u => arrayF10 (q n) (u/k n))
  let bound : ℝ → ℝ := fun u => Real.exp D * Real.exp (-(a/2)*u)
  have hbint : Integrable bound μ := by
    exact (integrableOn_exp_mul_Ioi (a := -(a/2)) (by linarith) (-1)).const_mul _
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) μ := by
    apply Eventually.of_forall
    intro n
    have hc : Continuous (fun u : ℝ => arrayF10 (q n) (u/k n)) :=
      (arrayF_continuous11 (q n)).comp (continuous_id.div_const _)
    exact (hc.measurable.indicator measurableSet_Iic).aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ u ∂μ, ‖G n u‖ ≤ bound u := by
    filter_upwards [hk2, hlow, hupp, hS] with n hkn hl hu hs
    have hkpos : 0 < k n := by linarith
    have hu_mem : ∀ᵐ u ∂μ, u ∈ Ioi (-1:ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hu_mem] with u hum
    change -1 < u at hum
    by_cases huδ : u ∈ Iic (δ*k n)
    · change u ≤ δ*k n at huδ
      dsimp [G]
      rw [Set.indicator_of_mem (show u ∈ Iic (δ*k n) from huδ)]
      have hxδ : u/k n ≤ δ := (div_le_iff₀ hkpos).2 huδ
      by_cases hu0 : 0 ≤ u
      · have hx0 : 0 ≤ u/k n := div_nonneg hu0 hkpos.le
        have hsm : 3*C*(u/k n) ≤ a :=
          (mul_le_mul_of_nonneg_left hxδ (by positivity : 0 ≤ 3*C)).trans hδsmall
        have hh := arrayF_linear_domination10 (q n) (u/k n) a C (k n) (hq n)
          hx0 (hxδ.trans hδhalf) hl hs hsm hkpos.le
        have heq : -a*k n*(u/k n)/2 = -(a/2)*u := by field_simp [hkpos.ne'] <;> ring
        rw [heq] at hh
        exact hh.trans (by
          dsimp [bound]
          have h1 : 1 ≤ Real.exp D := by simpa using Real.exp_le_exp.mpr hD
          simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      · have hxneg : u/k n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu0) hkpos.le
        have hxlo : -1/k n ≤ u/k n := div_le_div_of_nonneg_right hum.le hkpos.le
        have hh := arrayF_negative_bound11 (q n) (u/k n) (k n) M C (hq n) hkn hxlo hxneg hM hC hu hs
        apply hh.trans
        dsimp [bound, D]
        have h1 : 1 ≤ Real.exp (-(a/2)*u) := by
          have hh : 0 ≤ -(a/2)*u := mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_not_ge hu0)
          simpa using Real.exp_le_exp.mpr hh
        simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_pos (M+C)).le
    · dsimp [G]
      rw [Set.indicator_of_notMem huδ, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpoint : ∀ᵐ u ∂μ, Tendsto (fun n => G n u) atTop (𝓝 (Complex.exp (-(u:ℂ)*ℓ))) := by
    apply Eventually.of_forall
    intro u
    have hcut : ∀ᶠ n in atTop, u ≤ δ*k n := by
      filter_upwards [hk.eventually (eventually_ge_atTop (u/δ))] with n hn
      have h := (div_le_iff₀ hδ).1 hn
      simpa [mul_comm] using h
    apply (linear_arrayF_limit11 m q k ℓ C u hq hC hk hA hS).congr'
    filter_upwards [hcut] with n hn
    change arrayF10 (q n) (u/k n) = (Iic (δ*k n)).indicator (fun v : ℝ => arrayF10 (q n) (v/k n)) u
    rw [Set.indicator_of_mem (show u ∈ Iic (δ*k n) from hn)]
  have hdct : Tendsto (fun n => ∫ u, G n u ∂μ) atTop
      (𝓝 (∫ u, Complex.exp (-(u:ℂ)*ℓ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbint hpoint
  have hval : (∫ u, Complex.exp (-(u:ℂ)*ℓ) ∂μ) = Complex.exp ℓ / ℓ := by
    have hneg : (-ℓ).re < 0 := by rw [Complex.neg_re]; linarith
    have hh := integral_exp_mul_complex_Ioi hneg (-1)
    change (∫ u in Ioi (-1:ℝ), Complex.exp (-(u:ℂ)*ℓ)) = _
    calc
      _ = ∫ u in Ioi (-1:ℝ), Complex.exp (-ℓ*(u:ℂ)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun u : ℝ => by
          simp only [neg_mul]
          rw [mul_comm (u:ℂ) ℓ])
      _ = _ := by rw [hh]; norm_num <;> ring
  rw [hval] at hdct
  apply hdct.congr'
  filter_upwards [hk2] with n hn
  exact scaled_cutoff_integral11 (q n) (k n) δ (by linarith) hδ

-- Full moving endpoint in the linear regime.  The exponentially small
-- tail of the manuscript implies the explicitly stated scaled-tail limit.
theorem moving_endpoint_linear11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (k T : ℕ → ℝ) (ℓ : ℂ) (C δ : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1) (hC : 0 ≤ C)
    (hk : Tendsto k atTop atTop) (hℓ : 0 < ℓ.re)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1/2) (hδsmall : 3*C*δ ≤ ℓ.re/2)
    (hA : Tendsto (fun n => arrayA10 (q n) / (k n : ℂ)) atTop (𝓝 ℓ))
    (hS : ∀ᶠ n in atTop, arrayS10 (q n) ≤ C*k n)
    (hT : ∀ᶠ n in atTop, δ ≤ T n)
    (htail : Tendsto (fun n => k n * ∫ x in δ..T n, ‖arrayF10 (q n) x‖) atTop (𝓝 0)) :
    Tendsto (fun n => (k n:ℂ) * ∫ x in (-1/k n)..T n, arrayF10 (q n) x) atTop
      (𝓝 (Complex.exp ℓ / ℓ)) := by
  have htail' : Tendsto (fun n => (k n:ℂ) * ∫ x in δ..T n, arrayF10 (q n) x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ htail
    filter_upwards [hT, hk.eventually (eventually_ge_atTop 0)] with n hn hkn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hn) hkn
  have hlocal := linear_local_integral_limit11 m q k ℓ C δ hq hC hk hℓ hδ hδhalf hδsmall hA hS
  have hsum := hlocal.add htail'
  simp only [add_zero] at hsum
  apply hsum.congr'
  apply Eventually.of_forall
  intro n
  change (k n:ℂ) * (∫ x in (-1/k n)..δ, arrayF10 (q n) x) +
    (k n:ℂ) * (∫ x in δ..T n, arrayF10 (q n) x) =
    (k n:ℂ) * (∫ x in (-1/k n)..T n, arrayF10 (q n) x)
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    ((arrayF_continuous11 (q n)).intervalIntegrable _ _)
    ((arrayF_continuous11 (q n)).intervalIntegrable _ _)]


/-! Gaussian model for the second branch. The two moment identities replace
    integration by parts of the original product. All constants are uniform
    in the number of factors and in the imaginary part of s. -/

def gaussKernel11 (s t : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-s*(u:ℂ) - t*(u:ℂ)^2/2)

def gaussMoment11 (p : ℕ) (s t : ℂ) : ℂ :=
  ∫ u in Ioi (0:ℝ), (u:ℂ)^p * gaussKernel11 s t u

def gaussEnvelope11 (b : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  u^p * Real.exp (2/b-b*u^2/8)

theorem gaussEnvelope_integrable11 (b : ℝ) (hb : 0 < b) (p : ℕ) :
    IntegrableOn (gaussEnvelope11 b p) (Ioi (0:ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := b/8)
    (s := (p:ℝ)) (by positivity) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg p))
  have h' := h.const_mul (Real.exp (2/b))
  have he : (fun u : ℝ => Real.exp (2/b) * (u ^ (p:ℝ) * Real.exp (-(b/8)*u^2))) = gaussEnvelope11 b p := by
    funext u
    rw [gaussEnvelope11, Real.rpow_natCast, sub_eq_add_neg, Real.exp_add]
    rw [show -(b/8)*u^2 = -(b*u^2/8) by ring]
    ring
  rw [← he]
  exact h' 

theorem gaussEnvelope_nonneg11 (b : ℝ) (p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ gaussEnvelope11 b p u := by
  unfold gaussEnvelope11
  positivity

theorem gauss_exponent_bound11 (b u : ℝ) (hb : 0 < b) :
    u-b*u^2/4 ≤ 2/b-b*u^2/8 := by
  have he : b*(u-b*u^2/4) ≤ b*(2/b-b*u^2/8) := by
    have hb' : b*(2/b)=2 := by field_simp
    nlinarith [sq_nonneg (b*u-4)]
  exact le_of_mul_le_mul_left he hb

theorem gaussKernel_norm11 (s t : ℂ) (u : ℝ) :
    ‖gaussKernel11 s t u‖ = Real.exp (-s.re*u-t.re*u^2/2) := by
  rw [gaussKernel11, Complex.norm_exp]
  congr 1
  have hc : (u:ℂ)^2 = ((u^2:ℝ):ℂ) := by push_cast; ring
  rw [hc, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re] <;> ring

theorem gaussMoment_pointwise11 (b : ℝ) (hb : 0 < b) (s t : ℂ)
    (hs : -1 ≤ s.re) (ht : b ≤ t.re) (p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖(u:ℂ)^p * gaussKernel11 s t u‖ ≤ gaussEnvelope11 b p u := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu,
    gaussKernel_norm11, gaussEnvelope11]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu _)
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right hs hu
  have h2 := mul_le_mul_of_nonneg_right ht (sq_nonneg u)
  have h3 := gauss_exponent_bound11 b u hb
  nlinarith only [h1,h2,h3,mul_nonneg hb.le (sq_nonneg u)]

theorem gaussMoment_integrable11 (b : ℝ) (hb : 0 < b) (s t : ℂ)
    (hs : -1 ≤ s.re) (ht : b ≤ t.re) (p : ℕ) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^p * gaussKernel11 s t u) (Ioi (0:ℝ)) := by
  apply (gaussEnvelope_integrable11 b hb p).mono'
  · apply Continuous.aestronglyMeasurable
    unfold gaussKernel11
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    exact gaussMoment_pointwise11 b hb s t hs ht p hu.le

theorem gaussMoment_bound11 (b : ℝ) (hb : 0 < b) (s t : ℂ)
    (hs : -1 ≤ s.re) (ht : b ≤ t.re) (p : ℕ) :
    ‖gaussMoment11 p s t‖ ≤ ∫ u in Ioi (0:ℝ), gaussEnvelope11 b p u := by
  unfold gaussMoment11
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (gaussMoment_integrable11 b hb s t hs ht p).norm
    (gaussEnvelope_integrable11 b hb p)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
  exact gaussMoment_pointwise11 b hb s t hs ht p hu.le

theorem gaussKernel_deriv11 (s t : ℂ) (u : ℝ) :
    HasDerivAt (gaussKernel11 s t) ((-s-t*(u:ℂ))*gaussKernel11 s t u) u := by
  have hi := hasDerivAt_id' (u:ℂ)
  have h0 : HasDerivAt (fun z : ℂ => -s*z-t*z^2/2) (-s-t*(u:ℂ)) (u:ℂ) := by
    have hlin : HasDerivAt (fun z : ℂ => -s*z) (-s) (u:ℂ) := by
      simpa only [mul_one] using hi.const_mul (-s)
    have hsq : HasDerivAt (fun z : ℂ => z^2) (2*(u:ℂ)) (u:ℂ) := by
      convert hi.pow 2 using 1 <;> first | rfl | (norm_num <;> ring)
    have hquad : HasDerivAt (fun z : ℂ => t*z^2/2) (t*(u:ℂ)) (u:ℂ) := by
      convert (hsq.const_mul t).div_const 2 using 1 <;> first | rfl | ring
    exact hlin.sub hquad
  have h' : HasDerivAt (fun z : ℂ => Complex.exp (-s*z-t*z^2/2))
      ((-s-t*(u:ℂ))*Complex.exp (-s*(u:ℂ)-t*(u:ℂ)^2/2)) (u:ℂ) := by
    simpa only [mul_comm] using h0.cexp
  exact h'.comp_ofReal

-- The following identities are exactly FTC applied to E and u E.
theorem gaussMoment_identities11 (b : ℝ) (hb : 0 < b) (s t : ℂ)
    (hs : -1 ≤ s.re) (ht : b ≤ t.re) :
    s*gaussMoment11 0 s t = 1-t*gaussMoment11 1 s t ∧
    s*gaussMoment11 1 s t = gaussMoment11 0 s t-t*gaussMoment11 2 s t := by
  let E := gaussKernel11 s t
  have h0 : IntegrableOn E (Ioi (0:ℝ)) := by
    simpa [E] using gaussMoment_integrable11 b hb s t hs ht 0
  have h1 : IntegrableOn (fun u : ℝ => (u:ℂ)*E u) (Ioi (0:ℝ)) := by
    simpa [E] using gaussMoment_integrable11 b hb s t hs ht 1
  have h2 : IntegrableOn (fun u : ℝ => (u:ℂ)^2*E u) (Ioi (0:ℝ)) := by
    simpa [E] using gaussMoment_integrable11 b hb s t hs ht 2
  have hd0 : ∀ u : ℝ, HasDerivAt E (-s*E u-t*((u:ℂ)*E u)) u := by
    intro u
    convert gaussKernel_deriv11 s t u using 1 <;> first | rfl | ring
  have hd1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (x:ℂ)*E x)
      (E u-s*((u:ℂ)*E u)-t*((u:ℂ)^2*E u)) u := by
    intro u
    have hi := (hasDerivAt_id' (u:ℂ)).comp_ofReal
    convert hi.mul (hd0 u) using 1 <;> first | rfl | ring
  have hi0 := (h0.const_mul (-s)).sub (h1.const_mul t)
  have hi1 := (h0.sub (h1.const_mul s)).sub (h2.const_mul t)
  have hz0 := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ => hd0 u) hi0 h0
  have hz1 := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ => hd1 u) hi1 h1
  have he0 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd0 u) hi0 hz0
  have he1 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd1 u) hi1 hz1
  rw [integral_sub (h0.const_mul (-s)) (h1.const_mul t), integral_const_mul,
    integral_const_mul] at he0
  have he1a : (∫ u in Ioi (0:ℝ), E u - s*((u:ℂ)*E u) - t*((u:ℂ)^2*E u)) =
      (∫ u in Ioi (0:ℝ), E u - s*((u:ℂ)*E u)) -
        (∫ u in Ioi (0:ℝ), t*((u:ℂ)^2*E u)) :=
    integral_sub (h0.sub (h1.const_mul s)) (h2.const_mul t)
  have he1b : (∫ u in Ioi (0:ℝ), E u - s*((u:ℂ)*E u)) =
      (∫ u in Ioi (0:ℝ), E u) - (∫ u in Ioi (0:ℝ), s*((u:ℂ)*E u)) :=
    integral_sub h0 (h1.const_mul s)
  change (∫ u in Ioi (0:ℝ), E u - s*((u:ℂ)*E u) - t*((u:ℂ)^2*E u)) =
    0 - ((0:ℝ):ℂ) * E 0 at he1
  rw [he1a, he1b, integral_const_mul, integral_const_mul] at he1
  have hE0 : E 0 = 1 := by simp [E, gaussKernel11]
  rw [hE0, zero_sub] at he0
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at he1
  constructor
  · unfold gaussMoment11
    simp only [pow_zero, one_mul, pow_one]
    -- keep the kernel folded in the integrals
    change -s * (∫ u in Ioi (0:ℝ), gaussKernel11 s t u) -
      t*(∫ u in Ioi (0:ℝ), (u:ℂ)*gaussKernel11 s t u) = -1 at he0
    linear_combination -he0
  · unfold gaussMoment11
    simp only [pow_zero, one_mul, pow_one]
    change (∫ u in Ioi (0:ℝ), gaussKernel11 s t u) -
      s*(∫ u in Ioi (0:ℝ), (u:ℂ)*gaussKernel11 s t u) -
      t*(∫ u in Ioi (0:ℝ), (u:ℂ)^2*gaussKernel11 s t u) = 0 at he1
    linear_combination -he1

theorem gaussMoment_large_bound11 (b : ℝ) (hb : 0 < b) (s t : ℂ)
    (hs : -1 ≤ s.re) (ht : b ≤ t.re) :
    ‖s‖ * ‖1-s*gaussMoment11 0 s t‖ ≤
      ‖t‖ * ((∫ u in Ioi (0:ℝ), gaussEnvelope11 b 0 u) +
      ‖t‖*(∫ u in Ioi (0:ℝ), gaussEnvelope11 b 2 u)) := by
  obtain ⟨h0,h1⟩ := gaussMoment_identities11 b hb s t hs ht
  have he : s*(1-s*gaussMoment11 0 s t) =
      t*(gaussMoment11 0 s t-t*gaussMoment11 2 s t) := by
    calc
      _ = t*(s*gaussMoment11 1 s t) := by rw [h0]; ring
      _ = _ := by rw [h1]
  rw [← norm_mul, he, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖gaussMoment11 0 s t-t*gaussMoment11 2 s t‖ ≤
      ‖gaussMoment11 0 s t‖+‖t*gaussMoment11 2 s t‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add (gaussMoment_bound11 b hb s t hs ht 0)
        (mul_le_mul_of_nonneg_left (gaussMoment_bound11 b hb s t hs ht 2) (norm_nonneg _))

-- Nonvanishing on the closed right half-plane for a positive real quadratic coefficient.
-- If I=0, the first moment identity forces the positive density to average
-- Re(exp(-su)) to 1. Continuity then forces exp(-su)=1 for all u>0.
set_option maxHeartbeats 1200000 in
theorem gaussMoment_nonzero11 (s : ℂ) (τ : ℝ) (hτ : 0 < τ) (hs : 0 ≤ s.re) :
    gaussMoment11 0 s (τ:ℂ) ≠ 0 := by
  have ht : τ ≤ (τ:ℂ).re := by simp
  have hsl : -1 ≤ s.re := by linarith
  by_cases hsz : s = 0
  · subst s
    intro hzero
    have hi : IntegrableOn (gaussKernel11 0 (τ:ℂ)) (Ioi (0:ℝ)) := by
      simpa only [pow_zero, one_mul] using gaussMoment_integrable11 τ hτ 0 (τ:ℂ) hsl ht 0
    have he : (fun u : ℝ => (gaussKernel11 0 (τ:ℂ) u).re) = fun u : ℝ => Real.exp (-(τ/2)*u^2) := by
      funext u
      have hx : -((τ:ℂ)*(u:ℂ)^2/2) = ((-(τ/2)*u^2:ℝ):ℂ) := by push_cast; ring
      simp only [gaussKernel11, neg_zero, zero_mul, zero_sub, hx, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hr : (∫ u in Ioi (0:ℝ), (gaussKernel11 0 (τ:ℂ) u).re) = 0 := by
      have hri : (∫ u in Ioi (0:ℝ), (gaussKernel11 0 (τ:ℂ) u).re) =
          (∫ u in Ioi (0:ℝ), gaussKernel11 0 (τ:ℂ) u).re := integral_re hi
      have hz : (∫ u in Ioi (0:ℝ), gaussKernel11 0 (τ:ℂ) u) = 0 := by
        simpa only [gaussMoment11, pow_zero, one_mul] using hzero
      rw [hri, hz, Complex.zero_re]
    change (∫ u in Ioi (0:ℝ), (fun v : ℝ => (gaussKernel11 0 (τ:ℂ) v).re) u) = 0 at hr
    rw [he, integral_gaussian_Ioi] at hr
    exact (ne_of_gt (div_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos (half_pos hτ))) (by norm_num : (0:ℝ)<2))) hr
  intro hI
  obtain ⟨hm,_⟩ := gaussMoment_identities11 τ hτ s (τ:ℂ) hsl ht
  rw [hI, mul_zero] at hm
  have hM : (τ:ℂ)*gaussMoment11 1 s (τ:ℂ)=1 := by linear_combination hm
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let w : ℝ → ℝ := fun u => τ*u*Real.exp (-(τ/2)*u^2)
  let g : ℝ → ℝ := fun u => ((τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u)).re
  have hwint : Integrable w μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := τ/2) (s := (1:ℝ))
      (by positivity) (by norm_num)
    convert h.const_mul τ using 1 <;> simp [w, Real.rpow_one, mul_assoc]
  have hgint : Integrable g μ := by
    have h := (gaussMoment_integrable11 τ hτ s (τ:ℂ) hsl ht 1).const_mul (τ:ℂ)
    simpa [g, pow_one] using h.re
  have hw : (∫ u, w u ∂μ)=1 := by
    have hsl0 : -1 ≤ (0:ℂ).re := by norm_num
    obtain ⟨hm0,_⟩ := gaussMoment_identities11 τ hτ 0 (τ:ℂ) hsl0 ht
    have hm0' : (τ:ℂ)*gaussMoment11 1 0 (τ:ℂ)=1 := by
      simp only [zero_mul] at hm0
      linear_combination hm0
    have hi : Integrable (fun u : ℝ => (τ:ℂ)*((u:ℂ)*gaussKernel11 0 (τ:ℂ) u)) μ := by
      simpa only [pow_one] using (gaussMoment_integrable11 τ hτ 0 (τ:ℂ) hsl0 ht 1).const_mul (τ:ℂ)
    have hf : (fun u : ℝ => ((τ:ℂ)*((u:ℂ)*gaussKernel11 0 (τ:ℂ) u)).re) = w := by
      funext u
      have hx : -((τ:ℂ)*(u:ℂ)^2/2) = ((-(τ/2)*u^2:ℝ):ℂ) := by push_cast; ring
      simp only [gaussKernel11, neg_zero, zero_mul, zero_sub, hx, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re, w] <;> ring
    have hri : (∫ u : ℝ, ((τ:ℂ)*((u:ℂ)*gaussKernel11 0 (τ:ℂ) u)).re ∂μ) =
        (∫ u : ℝ, (τ:ℂ)*((u:ℂ)*gaussKernel11 0 (τ:ℂ) u) ∂μ).re := integral_re hi
    rw [← hf]
    change (∫ u : ℝ, ((τ:ℂ)*((u:ℂ)*gaussKernel11 0 (τ:ℂ) u)).re ∂μ) = 1
    rw [hri, integral_const_mul]
    simpa only [gaussMoment11, pow_one, Complex.one_re, μ] using congrArg Complex.re hm0'
  have hg : (∫ u, g u ∂μ)=1 := by
    have hi : Integrable (fun u : ℝ => (τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u)) μ := by
      simpa only [pow_one] using (gaussMoment_integrable11 τ hτ s (τ:ℂ) hsl ht 1).const_mul (τ:ℂ)
    have hri : (∫ u : ℝ, ((τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u)).re ∂μ) =
        (∫ u : ℝ, (τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u) ∂μ).re := integral_re hi
    change (∫ u : ℝ, ((τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u)).re ∂μ) = 1
    rw [hri, integral_const_mul]
    simpa only [gaussMoment11, pow_one, Complex.one_re, μ] using congrArg Complex.re hM
  have hfactor : ∀ u : ℝ, (τ:ℂ)*((u:ℂ)*gaussKernel11 s (τ:ℂ) u) =
        (w u:ℂ)*Complex.exp (-s*(u:ℂ)) := by
    intro u
    unfold gaussKernel11 w
    rw [sub_eq_add_neg, Complex.exp_add]
    have hquad : -((τ:ℂ)*(u:ℂ)^2/2) = ((-(τ/2)*u^2:ℝ):ℂ) := by
      push_cast; ring
    rw [hquad, ← Complex.ofReal_exp]
    push_cast
    ring
  have hge : ∀ u : ℝ, 0 < u → g u ≤ w u := by
    intro u hu
    have he := hfactor u
    have hnon : 0 ≤ w u := by dsimp [w]; positivity
    have hnorm : ‖Complex.exp (-s*(u:ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
    have hr := (le_abs_self (Complex.exp (-s*(u:ℂ))).re).trans
      (Complex.abs_re_le_norm _)
    unfold g
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa using mul_le_mul_of_nonneg_left (hr.trans hnorm) hnon
  have hgeae : g ≤ᵐ[μ] w := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    exact hge u hu
  have hae := (integral_eq_iff_of_ae_le hgint hwint hgeae).mp (hg.trans hw.symm)
  have hgc : Continuous g := by unfold g gaussKernel11; fun_prop
  have hwc : Continuous w := by unfold w; fun_prop
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) hae isOpen_Ioi hgc.continuousOn hwc.continuousOn
  have hRe : ∀ u : ℝ, 0 < u → (Complex.exp (-s*(u:ℂ))).re = 1 := by
    intro u hu
    have hu' : u ∈ Ioi (0:ℝ) := hu
    have hh := heq hu'
    have he : g u = w u * (Complex.exp (-s*(u:ℂ))).re := by
      unfold g
      rw [hfactor u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [he] at hh
    have hwpos : 0 < w u := by dsimp [w]; positivity
    exact mul_left_cancel₀ hwpos.ne' (hh.trans (mul_one (w u)).symm)
  -- Re(s)>0 is already impossible at u=1.
  have hs0 : s.re=0 := by
    by_contra hh
    have hpos : 0 < s.re := lt_of_le_of_ne hs (Ne.symm hh)
    have hnorm : ‖Complex.exp (-s)‖ < 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero, Complex.neg_re]
      exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hpos)
    have h := hRe 1 (by norm_num)
    simp only [Complex.ofReal_one, mul_one] at h
    have hr := (le_abs_self (Complex.exp (-s)).re).trans (Complex.abs_re_le_norm _)
    linarith
  -- For a nonzero purely imaginary s, choose u so the phase is ±π.
  have hsi : s.im ≠ 0 := by
    intro h
    apply hsz
    apply Complex.ext
    · simpa only [Complex.zero_re] using hs0
    · simpa only [Complex.zero_im] using h
  let u : ℝ := Real.pi / |s.im|
  have hu : 0 < u := div_pos Real.pi_pos (abs_pos.mpr hsi)
  have hh := hRe u hu
  rw [Complex.exp_re] at hh
  have hre : (-s*(u:ℂ)).re=0 := by simp [Complex.mul_re, hs0]
  have him : (-s*(u:ℂ)).im = -s.im*u := by simp [Complex.mul_im]
  rw [hre, Real.exp_zero, one_mul, him] at hh
  have hphase : Real.cos (-s.im*u) = -1 := by
    rcases lt_or_gt_of_ne hsi with hneg | hpos
    · rw [show -s.im*u=Real.pi by dsimp [u]; rw [abs_of_neg hneg]; field_simp [hsi]]
      exact Real.cos_pi
    · rw [show -s.im*u= -Real.pi by dsimp [u]; rw [abs_of_pos hpos]; field_simp [hsi], Real.cos_neg, Real.cos_pi]
  linarith

-- A uniform estimate for the truncated product, after scaling by r = sqrt(k).
-- The envelope is integrable and independent of s, t and r.
def gaussCutoff11 {m : ℕ} (q : Fin m → ℂ) (r δ : ℝ) : ℝ → ℂ :=
  (Iic (δ*r)).indicator (fun u => arrayF10 q (u/r))

def gaussErrorEnvelope11 (b C δ : ℝ) (u : ℝ) : ℝ :=
  2*C*gaussEnvelope11 b 3 u + δ⁻¹*gaussEnvelope11 b 1 u

theorem gaussErrorEnvelope_integrable11 (b C δ : ℝ) (hb : 0 < b) :
    IntegrableOn (gaussErrorEnvelope11 b C δ) (Ioi (0:ℝ)) := by
  exact ((gaussEnvelope_integrable11 b hb 3).const_mul (2*C)).add
    ((gaussEnvelope_integrable11 b hb 1).const_mul δ⁻¹)

theorem gaussCutoff_pointwise11 {m : ℕ} (q : Fin m → ℂ) (r b C δ : ℝ)
    (hr : 1 ≤ r) (hb : 0 < b) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hδhalf : δ ≤ 1/2) (hδsmall : 8*C*δ ≤ b)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hA : -1 ≤ (arrayA10 q).re)
    (hB : b*r^2 ≤ (arrayB10 q).re) (hS : arrayS10 q ≤ C*r^2)
    {u : ℝ} (hu : 0 < u) :
    r * ‖gaussCutoff11 q r δ u - gaussKernel11 (arrayA10 q/(r:ℂ))
      (arrayB10 q/(r:ℂ)^2) u‖ ≤ gaussErrorEnvelope11 b C δ u := by
  have hrpos : 0 < r := by linarith
  let s := arrayA10 q/(r:ℂ)
  let t := arrayB10 q/(r:ℂ)^2
  have hs : -1 ≤ s.re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    apply (le_div_iff₀ hrpos).2
    linarith
  have ht : b ≤ t.re := by
    dsimp [t]
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact (le_div_iff₀ (sq_pos_of_pos hrpos)).2 hB
  have hEnv : ‖gaussKernel11 s t u‖ ≤ gaussEnvelope11 b 0 u := by
    simpa using gaussMoment_pointwise11 b hb s t hs ht 0 hu.le
  change r * ‖gaussCutoff11 q r δ u-gaussKernel11 s t u‖ ≤ _
  by_cases hc : u ≤ δ*r
  · have hx : 0 ≤ u/r := div_nonneg hu.le hrpos.le
    have hxδ : u/r ≤ δ := (div_le_iff₀ hrpos).2 hc
    have hxhalf : |u/r| ≤ 1/2 := by rw [abs_of_nonneg hx]; exact hxδ.trans hδhalf
    let R := arrayR10 q (u/r)
    let z := -s*(u:ℂ)-t*(u:ℂ)^2/2
    have hR : ‖R‖ ≤ 2*C*u^3/r := by
      have hh := arrayR_bound10 q (u/r) hq hxhalf
      rw [abs_of_nonneg hx] at hh
      apply hh.trans
      calc
        2*(u/r)^3*arrayS10 q ≤ 2*(u/r)^3*(C*r^2) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
        _ = _ := by field_simp [hrpos.ne'] <;> ring
    have hR' : ‖R‖ ≤ b*u^2/4 := by
      apply hR.trans
      have hm := mul_le_mul_of_nonneg_left hδsmall (sq_nonneg u)
      have hm' := mul_le_mul_of_nonneg_left hxδ (show 0 ≤ 8*C*u^2 by positivity)
      have he : 8*C*u^2*(u/r) = 4*(2*C*u^3/r) := by ring
      rw [he] at hm'
      nlinarith only [hm,hm']
    have hz : z.re ≤ u-b*u^2/2 := by
      dsimp [z]
      have hc' : (u:ℂ)^2 = ((u^2:ℝ):ℂ) := by push_cast; ring
      rw [hc', show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re]
      nlinarith only [mul_le_mul_of_nonneg_right hs hu.le,
        mul_le_mul_of_nonneg_right ht (sq_nonneg u)]
    have hF : arrayF10 q (u/r) = Complex.exp (z+R) := by
      rw [arrayF_expansion10 q (u/r) hq hxhalf]
      congr 1
      dsimp [z,R,s,t]
      push_cast
      have hne : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      field_simp [hne] <;> ring
    rw [gaussCutoff11, Set.indicator_of_mem (show u ∈ Iic (δ*r) from hc), hF]
    change r*‖Complex.exp (z+R)-Complex.exp z‖ ≤ _
    rw [Complex.exp_add, show Complex.exp z * Complex.exp R - Complex.exp z =
      Complex.exp z * (Complex.exp R - 1) by ring, norm_mul, Complex.norm_exp]
    have hExp : ‖Complex.exp R-1‖ ≤ ‖R‖*Real.exp ‖R‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp R 1
    calc
      r*(Real.exp z.re*‖Complex.exp R-1‖) ≤
          r*(Real.exp z.re*(‖R‖*Real.exp ‖R‖)) := by gcongr
      _ = (r*‖R‖)*Real.exp (z.re+‖R‖) := by rw [Real.exp_add]; ring
      _ ≤ (2*C*u^3)*Real.exp (2/b-b*u^2/8) := by
        apply mul_le_mul
        · have hh := (le_div_iff₀ hrpos).1 (show ‖R‖ ≤ 2*C*u^3/r from hR)
          simpa [mul_comm] using hh
        · apply Real.exp_le_exp.mpr
          exact (show z.re+‖R‖ ≤ u-b*u^2/4 by linarith).trans (gauss_exponent_bound11 b u hb)
        · positivity
        · positivity
      _ ≤ _ := by
        unfold gaussErrorEnvelope11 gaussEnvelope11
        have h := mul_nonneg (inv_nonneg.mpr hδ.le)
          (mul_nonneg hu.le (Real.exp_pos (2/b-b*u^2/8)).le)
        simp only [pow_one]
        linarith only [h]
  · rw [gaussCutoff11, Set.indicator_of_notMem (show u ∉ Iic (δ*r) from hc), zero_sub, norm_neg]
    have hru : r ≤ δ⁻¹*u := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hδ).2 (by linarith [lt_of_not_ge hc])
    calc
      r*‖gaussKernel11 s t u‖ ≤ (δ⁻¹*u)*gaussEnvelope11 b 0 u := by
        exact mul_le_mul hru hEnv (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        unfold gaussErrorEnvelope11 gaussEnvelope11
        simp only [pow_zero, one_mul, pow_one]
        have h := mul_nonneg (show 0 ≤ 2*C by positivity)
          (mul_nonneg (pow_nonneg hu.le 3) (Real.exp_pos (2/b-b*u^2/8)).le)
        nlinarith only [h]

theorem gaussCutoff_integral11 {m : ℕ} (q : Fin m → ℂ) (r δ : ℝ)
    (hr : 0 < r) (hδ : 0 < δ) :
    (∫ u in Ioi (0:ℝ), gaussCutoff11 q r δ u) =
      (r:ℂ)*∫ x in (0:ℝ)..δ, arrayF10 q x := by
  rw [gaussCutoff11, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have he : Iic (δ*r) ∩ Ioi (0:ℝ) = Ioc (0:ℝ) (δ*r) := by ext u; simp [and_comm]
  rw [he, ← intervalIntegral.integral_of_le (mul_nonneg hδ.le hr.le),
    intervalIntegral.integral_comp_div _ hr.ne']
  rw [zero_div, show δ*r/r=δ by field_simp [hr.ne']] <;>
    (first | rfl | simp [Algebra.smul_def])

-- The error estimate is O(1) after multiplying the original integral by k.
theorem gauss_local_approximation11 {m : ℕ} (q : Fin m → ℂ) (r b C δ : ℝ)
    (hr : 1 ≤ r) (hb : 0 < b) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hδhalf : δ ≤ 1/2) (hδsmall : 8*C*δ ≤ b)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hA : -1 ≤ (arrayA10 q).re)
    (hB : b*r^2 ≤ (arrayB10 q).re) (hS : arrayS10 q ≤ C*r^2) :
    ‖((r:ℂ)^2)*(∫ x in (0:ℝ)..δ, arrayF10 q x) - (r:ℂ)*
      gaussMoment11 0 (arrayA10 q/(r:ℂ)) (arrayB10 q/(r:ℂ)^2)‖ ≤
      ∫ u in Ioi (0:ℝ), gaussErrorEnvelope11 b C δ u := by
  have hrpos : 0 < r := by linarith
  let s := arrayA10 q/(r:ℂ)
  let t := arrayB10 q/(r:ℂ)^2
  let G := gaussCutoff11 q r δ
  let E := gaussKernel11 s t
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hs : -1 ≤ s.re := by dsimp [s]; rw [Complex.div_ofReal_re]; exact (le_div_iff₀ hrpos).2 (by linarith)
  have ht : b ≤ t.re := by dsimp [t]; rw [← Complex.ofReal_pow, Complex.div_ofReal_re]; exact (le_div_iff₀ (sq_pos_of_pos hrpos)).2 hB
  have hE : Integrable E μ := by simpa [E] using gaussMoment_integrable11 b hb s t hs ht 0
  have hbound := gaussErrorEnvelope_integrable11 b C δ hb
  have hD : Integrable (fun u => (r:ℂ)*(G u-E u)) μ := by
    apply hbound.mono'
    · have hG : Measurable G := by
        unfold G gaussCutoff11
        exact ((arrayF_continuous11 q).comp (continuous_id.div_const _)).measurable.indicator measurableSet_Iic
      have hEm : Measurable E := by unfold E gaussKernel11; fun_prop
      exact (measurable_const.mul (hG.sub hEm)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      exact gaussCutoff_pointwise11 q r b C δ hr hb hC hδ hδhalf hδsmall hq hA hB hS hu
  have hG : Integrable G μ := by
    have h := hD.const_mul ((r:ℂ)⁻¹)
    have hne : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have he : (fun u => (r:ℂ)⁻¹*((r:ℂ)*(G u-E u))) = fun u => G u-E u := by
      funext u; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [he] at h
    have hh := h.add hE
    have hf : ((fun u => G u-E u) + E) = G := by
      funext u
      change G u - E u + E u = G u
      exact sub_add_cancel _ _
    rw [hf] at hh
    exact hh
  have hI : ‖∫ u, (r:ℂ)*(G u-E u) ∂μ‖ ≤ ∫ u, gaussErrorEnvelope11 b C δ u ∂μ := by
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae hD.norm hbound
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    exact gaussCutoff_pointwise11 q r b C δ hr hb hC hδ hδhalf hδsmall hq hA hB hS hu
  rw [integral_const_mul, integral_sub hG hE] at hI
  have hGval : (∫ u, G u ∂μ)=(r:ℂ)*∫ x in (0:ℝ)..δ, arrayF10 q x := gaussCutoff_integral11 q r δ hrpos hδ
  have hEval : (∫ u, E u ∂μ)=gaussMoment11 0 s t := by simp [E,gaussMoment11,μ]
  rw [hGval,hEval] at hI
  convert hI using 2 <;> ring

-- Continuity of the model moment on the region used in the compactness argument.
theorem gaussMoment_limit11 (s t : ℕ → ℂ) (s₀ t₀ : ℂ) (b : ℝ) (hb : 0 < b)
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hse : ∀ᶠ n in atTop, -1 ≤ (s n).re) (hte : ∀ᶠ n in atTop, b ≤ (t n).re) :
    Tendsto (fun n => gaussMoment11 0 (s n) (t n)) atTop
      (𝓝 (gaussMoment11 0 s₀ t₀)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (gaussKernel11 (s n) (t n)) μ := by
    apply Eventually.of_forall
    intro n; apply Continuous.aestronglyMeasurable; unfold gaussKernel11; fun_prop
  have hdom : ∀ᶠ n in atTop, ∀ᵐ u ∂μ, ‖gaussKernel11 (s n) (t n) u‖ ≤ gaussEnvelope11 b 0 u := by
    filter_upwards [hse,hte] with n hsn htn
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    simpa using gaussMoment_pointwise11 b hb (s n) (t n) hsn htn 0 hu.le
  have hpoint : ∀ᵐ u ∂μ, Tendsto (fun n => gaussKernel11 (s n) (t n) u) atTop (𝓝 (gaussKernel11 s₀ t₀ u)) := by
    apply Eventually.of_forall; intro u
    unfold gaussKernel11
    apply Complex.continuous_exp.continuousAt.tendsto.comp
    exact (hs.neg.mul tendsto_const_nhds).sub ((ht.mul tendsto_const_nhds).div_const 2)
  have h := tendsto_integral_filter_of_dominated_convergence (gaussEnvelope11 b 0)
    hmeas hdom (gaussEnvelope_integrable11 b hb 0) hpoint
  simpa [gaussMoment11,μ] using h

-- A single compactness contradiction handles BOTH bounded and unbounded A/sqrt(k).
-- No subsequence assumption is imposed on the conclusion.
theorem gaussModel_bounded_impossible11 (r : ℕ → ℝ) (s t : ℕ → ℂ) (τ M : ℝ)
    (hτ : 0 < τ) (hM : 0 ≤ M) (hr : Tendsto r atTop atTop)
    (hsr : Tendsto (fun n => s n/(r n:ℂ)) atTop (𝓝 0))
    (hsre : ∀ᶠ n in atTop, -1/r n ≤ (s n).re)
    (ht : Tendsto t atTop (𝓝 (τ:ℂ)))
    (hbad : ∀ᶠ n in atTop, r n*‖gaussMoment11 0 (s n) (t n)‖ ≤ M) : False := by
  let b := τ/2
  have hb : 0 < b := by dsimp [b]; positivity
  let I := fun n => gaussMoment11 0 (s n) (t n)
  have hr1 : ∀ᶠ n in atTop, 1 ≤ r n := hr.eventually (eventually_ge_atTop 1)
  have hri : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hse : ∀ᶠ n in atTop, -1 ≤ (s n).re := by
    filter_upwards [hr1,hsre] with n hn hs
    apply le_trans _ hs
    exact (le_div_iff₀ (show 0 < r n by linarith)).2 (by linarith)
  have htre := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hte : ∀ᶠ n in atTop, b ≤ (t n).re := by
    have hh : b < (τ:ℂ).re := by dsimp [b]; simp; linarith
    exact (htre.eventually (eventually_gt_nhds hh)).mono (fun _ h => h.le)
  have htN : Tendsto (fun n => ‖t n‖) atTop (𝓝 τ) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using continuous_norm.continuousAt.tendsto.comp ht
  have htU : ∀ᶠ n in atTop, ‖t n‖ ≤ τ+1 := by
    exact (htN.eventually (eventually_lt_nhds (show τ < τ+1 by linarith))).mono (fun _ h => h.le)
  have hI : Tendsto I atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => M*(r n)⁻¹) atTop (𝓝 (0:ℝ)) from ?_)
    · filter_upwards [hbad,hr1] with n hn hnr
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (show 0 < r n by linarith)).2 (by simpa [I,mul_comm] using hn)
    · simpa using (tendsto_const_nhds (x := M)).mul hri
  have hSI : Tendsto (fun n => s n*I n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => M*‖s n/(r n:ℂ)‖) atTop (𝓝 (0:ℝ)) from ?_)
    · filter_upwards [hbad,hr1] with n hn hnr
      have hp : 0 < r n := by linarith
      rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      calc
        ‖s n‖*‖I n‖ = (‖s n‖/r n)*(r n*‖I n‖) := by field_simp [hp.ne'] <;> ring
        _ ≤ M*(‖s n‖/r n) := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hn (by positivity)
    · have hh := continuous_norm.continuousAt.tendsto.comp hsr
      simpa only [norm_zero,mul_zero] using (tendsto_const_nhds (x := M)).mul hh
  have hclose : ∀ᶠ n in atTop, ‖s n*I n‖ < 1/2 := by
    have hh := continuous_norm.continuousAt.tendsto.comp hSI
    simp only [norm_zero] at hh
    exact hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))
  let C0 : ℝ := ∫ u in Ioi (0:ℝ), gaussEnvelope11 b 0 u
  let C2 : ℝ := ∫ u in Ioi (0:ℝ), gaussEnvelope11 b 2 u
  have hC0 : 0 ≤ C0 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    exact gaussEnvelope_nonneg11 b 0 hu.le
  have hC2 : 0 ≤ C2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
    exact gaussEnvelope_nonneg11 b 2 hu.le
  let L := 2*(τ+1)*(C0+(τ+1)*C2)
  have hbounded : ∀ᶠ n in atTop, ‖s n‖ ≤ L := by
    filter_upwards [hclose,hse,hte,htU] with n hc hs ht hn
    have h1 : 1/2 ≤ ‖1-s n*I n‖ := by
      have hh := norm_add_le (1-s n*I n) (s n*I n)
      rw [show (1-s n*I n)+s n*I n=1 by ring,norm_one] at hh
      linarith
    have h2 := gaussMoment_large_bound11 b hb (s n) (t n) hs ht
    change ‖s n‖*‖1-s n*I n‖ ≤ ‖t n‖*(C0+‖t n‖*C2) at h2
    have h3 : ‖t n‖*(C0+‖t n‖*C2) ≤ (τ+1)*(C0+(τ+1)*C2) := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (s n))
    dsimp [L]
    linarith only [h4,h2,h3]
  have hfreq : ∃ᶠ n in atTop, s n ∈ Metric.closedBall (0:ℂ) L :=
    (hbounded.mono (fun n hn => by simpa [Metric.mem_closedBall,dist_eq_norm] using hn)).frequently
  obtain ⟨s₀,_,φ,hφ,hsφ⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  have hφtop := hφ.tendsto_atTop
  have hs₀ : 0 ≤ s₀.re := by
    have hlow : Tendsto (fun n => -1/r (φ n)) atTop (𝓝 0) := by
      simpa [neg_div,one_div] using (hri.comp hφtop).neg
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hsφ
    exact le_of_tendsto_of_tendsto hlow hh (hφtop.eventually hsre)
  have hlim := gaussMoment_limit11 (s ∘ φ) (t ∘ φ) s₀ (τ:ℂ) b hb hsφ
    (ht.comp hφtop) (hφtop.eventually hse) (hφtop.eventually hte)
  have hzero : gaussMoment11 0 s₀ (τ:ℂ)=0 :=
    tendsto_nhds_unique hlim (hI.comp hφtop)
  exact gaussMoment_nonzero11 s₀ τ hτ hs₀ hzero

theorem gaussModel_divergence11 (r : ℕ → ℝ) (s t : ℕ → ℂ) (τ : ℝ)
    (hτ : 0 < τ) (hr : Tendsto r atTop atTop)
    (hsr : Tendsto (fun n => s n/(r n:ℂ)) atTop (𝓝 0))
    (hsre : ∀ᶠ n in atTop, -1/r n ≤ (s n).re)
    (ht : Tendsto t atTop (𝓝 (τ:ℂ))) :
    Tendsto (fun n => r n*‖gaussMoment11 0 (s n) (t n)‖) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  by_contra h
  have hf : ∃ᶠ n in atTop, r n*‖gaussMoment11 0 (s n) (t n)‖ < M := by
    simpa only [Filter.Frequently,not_lt] using h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hf
  have htop := hφ.tendsto_atTop
  have hh : ∀ᶠ n in atTop, (r ∘ φ) n * ‖gaussMoment11 0 ((s ∘ φ) n) ((t ∘ φ) n)‖ ≤ max M 0 := by
    exact Eventually.of_forall (fun n => (hbad n).le.trans (le_max_left _ _))
  exact gaussModel_bounded_impossible11 (r ∘ φ) (s ∘ φ) (t ∘ φ) τ (max M 0)
    hτ (le_max_right _ _) (hr.comp htop) (hsr.comp htop) (htop.eventually hsre) (ht.comp htop) hh

-- Second branch of the manuscript, including both bounded and unbounded A/sqrt(k).
theorem moving_endpoint_gaussian11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (k T : ℕ → ℝ) (τ C δ : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hk : Tendsto k atTop atTop) (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hδsmall : 8*C*δ ≤ τ/2)
    (hA : Tendsto (fun n => arrayA10 (q n)/(k n:ℂ)) atTop (𝓝 0))
    (hAre : ∀ᶠ n in atTop, -1 ≤ (arrayA10 (q n)).re)
    (hB : Tendsto (fun n => arrayB10 (q n)/(k n:ℂ)) atTop (𝓝 (τ:ℂ)))
    (hS : ∀ᶠ n in atTop, arrayS10 (q n) ≤ C*k n)
    (hT : ∀ᶠ n in atTop, δ ≤ T n)
    (htail : Tendsto (fun n => k n * ∫ x in δ..T n, ‖arrayF10 (q n) x‖) atTop (𝓝 0)) :
    Tendsto (fun n => k n*‖∫ x in (-1/k n)..T n, arrayF10 (q n) x‖) atTop atTop := by
  let r : ℕ → ℝ := fun n => Real.sqrt (k n)
  let s : ℕ → ℂ := fun n => arrayA10 (q n)/(r n:ℂ)
  let t : ℕ → ℂ := fun n => arrayB10 (q n)/(r n:ℂ)^2
  let b := τ/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hk2 : ∀ᶠ n in atTop, 2 ≤ k n := hk.eventually (eventually_ge_atTop 2)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hk.eventually (eventually_ge_atTop ((max M 0)^2))] with n hn
    have hk0 : 0 ≤ k n := (sq_nonneg _).trans hn
    have hsq := Real.sq_sqrt hk0
    have hr0 := Real.sqrt_nonneg (k n)
    dsimp [r]
    have hh : max M 0 ≤ Real.sqrt (k n) := by
      by_contra! h
      have hp := mul_pos (sub_pos.mpr h) (show 0 < max M 0 + Real.sqrt (k n) by linarith)
      nlinarith only [hp,hn,hsq]
    exact (le_max_left M 0).trans hh
  have hrsq : ∀ᶠ n in atTop, (r n)^2=k n := hk2.mono (fun n hn => Real.sq_sqrt (by linarith))
  have hr1 : ∀ᶠ n in atTop, 1 ≤ r n := hr.eventually (eventually_ge_atTop 1)
  have hsr : Tendsto (fun n => s n/(r n:ℂ)) atTop (𝓝 0) := by
    apply hA.congr'
    filter_upwards [hrsq] with n hn
    dsimp [s]
    rw [div_div, ← pow_two, ← Complex.ofReal_pow, hn]
  have ht : Tendsto t atTop (𝓝 (τ:ℂ)) := by
    apply hB.congr'
    filter_upwards [hrsq] with n hn
    dsimp [t]
    rw [← Complex.ofReal_pow,hn]
  have hsre : ∀ᶠ n in atTop, -1/r n ≤ (s n).re := by
    filter_upwards [hAre,hr1] with n ha hn
    dsimp [s]
    rw [Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right ha (by linarith)
  have hmodel := gaussModel_divergence11 r s t τ hτ hr hsr hsre ht
  have hBre := Complex.continuous_re.continuousAt.tendsto.comp hB
  have hBlow : ∀ᶠ n in atTop, b*k n ≤ (arrayB10 (q n)).re := by
    have hh : b < (τ:ℂ).re := by dsimp [b]; simp; linarith
    filter_upwards [hk2,hBre.eventually (eventually_gt_nhds hh)] with n hn h
    change b < (arrayB10 (q n) / (k n:ℂ)).re at h
    rw [Complex.div_ofReal_re] at h
    exact (le_div_iff₀ (show 0 < k n by linarith)).1 h.le
  have hAReU : ∀ᶠ n in atTop, (arrayA10 (q n)).re ≤ k n := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hA
    filter_upwards [hk2,hh.eventually (eventually_lt_nhds (by norm_num : (0:ℂ).re < 1))] with n hn h
    change (arrayA10 (q n) / (k n:ℂ)).re < 1 at h
    rw [Complex.div_ofReal_re] at h
    simpa using (div_le_iff₀ (show 0 < k n by linarith)).1 h.le
  let D : ℝ := (∫ u in Ioi (0:ℝ), gaussErrorEnvelope11 b C δ u)+Real.exp (1+C)+1
  have htail1 : ∀ᶠ n in atTop, k n*(∫ x in δ..T n, ‖arrayF10 (q n) x‖) ≤ 1 :=
    (htail.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).mono (fun _ h => h.le)
  have happrox : ∀ᶠ n in atTop,
      ‖(k n:ℂ)*(∫ x in (-1/k n)..T n, arrayF10 (q n) x)-
        (r n:ℂ)*gaussMoment11 0 (s n) (t n)‖ ≤ D := by
    filter_upwards [hk2,hr1,hrsq,hAre,hBlow,hS,hAReU,hT,htail1] with n hkn hrn hrsqn ha hb' hsn hau htn htailn
    have hkpos : 0 < k n := by linarith
    have hpos := gauss_local_approximation11 (q n) (r n) b C δ hrn hb hC hδ hδhalf hδsmall
      (hq n) ha (by rwa [hrsqn]) (by rwa [hrsqn])
    have hpos' : ‖(k n:ℂ)*(∫ x in (0:ℝ)..δ, arrayF10 (q n) x) -
        (r n:ℂ)*gaussMoment11 0 (s n) (t n)‖ ≤
        ∫ u in Ioi (0:ℝ), gaussErrorEnvelope11 b C δ u := by
      simpa only [s, t, ← Complex.ofReal_pow, hrsqn] using hpos
    have hneg : ‖(k n:ℂ)*(∫ x in (-1/k n)..(0:ℝ), arrayF10 (q n) x)‖ ≤ Real.exp (1+C) := by
      have hlo : -1/k n ≤ (0:ℝ) := div_nonpos_of_nonpos_of_nonneg (by norm_num) hkpos.le
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkpos]
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := arrayF10 (q n)) hlo
      have hconst : (∫ x in (-1/k n)..(0:ℝ), ‖arrayF10 (q n) x‖) ≤
          (∫ x in (-1/k n)..(0:ℝ), Real.exp (1+C)) := by
        apply intervalIntegral.integral_mono_on hlo
        · exact (arrayF_continuous11 (q n)).norm.intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
        · intro x hx
          exact arrayF_negative_bound11 (q n) x (k n) 1 C (hq n) hkn hx.1 hx.2 (by norm_num) hC
            (by simpa using hau) hsn
      have he : k n*(∫ x in (-1/k n)..(0:ℝ), Real.exp (1+C))=Real.exp (1+C) := by
        rw [intervalIntegral.integral_const]
        simp only [zero_sub, smul_eq_mul]
        field_simp [hkpos.ne'] <;> ring
      exact (mul_le_mul_of_nonneg_left (hnorm.trans hconst) hkpos.le).trans_eq he
    have htail' : ‖(k n:ℂ)*(∫ x in δ..T n, arrayF10 (q n) x)‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkpos]
      exact (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm htn) hkpos.le).trans htailn
    have hc := arrayF_continuous11 (q n)
    have hsum : (∫ x in (-1/k n)..T n, arrayF10 (q n) x) =
      (∫ x in (-1/k n)..(0:ℝ), arrayF10 (q n) x) + (∫ x in (0:ℝ)..δ, arrayF10 (q n) x) +
      (∫ x in δ..T n, arrayF10 (q n) x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rw [hsum]
    have he : (k n:ℂ)*((∫ x in (-1/k n)..(0:ℝ), arrayF10 (q n) x)+
          (∫ x in (0:ℝ)..δ, arrayF10 (q n) x)+(∫ x in δ..T n, arrayF10 (q n) x))-
          (r n:ℂ)*gaussMoment11 0 (s n) (t n) =
        ((k n:ℂ)*(∫ x in (0:ℝ)..δ, arrayF10 (q n) x)-(r n:ℂ)*gaussMoment11 0 (s n) (t n))+
        (k n:ℂ)*(∫ x in (-1/k n)..(0:ℝ), arrayF10 (q n) x)+
        (k n:ℂ)*(∫ x in δ..T n, arrayF10 (q n) x) := by ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ htail')
    exact (norm_add_le _ _).trans (add_le_add hpos' hneg)
  apply tendsto_atTop.2
  intro M
  filter_upwards [happrox,hmodel.eventually (eventually_ge_atTop (M+D)),hk2,hr1] with n ha hm hkn hrn
  have ht := norm_add_le ((r n:ℂ)*gaussMoment11 0 (s n) (t n)-
      (k n:ℂ)*(∫ x in (-1/k n)..T n, arrayF10 (q n) x))
      ((k n:ℂ)*(∫ x in (-1/k n)..T n, arrayF10 (q n) x))
  rw [sub_add_cancel, norm_sub_rev ((r n:ℂ)*gaussMoment11 0 (s n) (t n)) _] at ht
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ r n by linarith),
    abs_of_nonneg (show 0 ≤ k n by linarith)] at ht ha
  linarith

-- One public theorem containing both conclusions of the endpoint lemma.
-- The tail assumption is weaker than the manuscript's exponential tail;
-- only convergence of k times the absolute tail is used in the proof.
theorem moving_endpoint_complete11 (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℂ)
    (k T : ℕ → ℝ) (C δ₀ : ℝ)
    (hq : ∀ n j, ‖q n j‖ ≤ 1) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (hk : Tendsto k atTop atTop)
    (hAre : ∀ᶠ n in atTop, -1 ≤ (arrayA10 (q n)).re)
    (hS : ∀ᶠ n in atTop, arrayS10 (q n) ≤ C*k n)
    (htails : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∀ᶠ n in atTop, δ ≤ T n) ∧
      Tendsto (fun n => k n*∫ x in δ..T n, ‖arrayF10 (q n) x‖) atTop (𝓝 0)) :
    (∀ ℓ : ℂ, 0 < ℓ.re →
      Tendsto (fun n => arrayA10 (q n)/(k n:ℂ)) atTop (𝓝 ℓ) →
      Tendsto (fun n => (k n:ℂ)*∫ x in (-1/k n)..T n, arrayF10 (q n) x) atTop
        (𝓝 (Complex.exp ℓ/ℓ))) ∧
    (∀ τ : ℝ, 0 < τ →
      Tendsto (fun n => arrayA10 (q n)/(k n:ℂ)) atTop (𝓝 0) →
      Tendsto (fun n => arrayB10 (q n)/(k n:ℂ)) atTop (𝓝 (τ:ℂ)) →
      Tendsto (fun n => k n*‖∫ x in (-1/k n)..T n, arrayF10 (q n) x‖) atTop atTop) := by
  constructor
  · intro ℓ hℓ ha
    let δ := min δ₀ (min (1/2) (ℓ.re/(6*(C+1))))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hd0 : δ ≤ δ₀ := min_le_left _ _
    have hdhalf : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hds : δ ≤ ℓ.re/(6*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hdsmall : 3*C*δ ≤ ℓ.re/2 := by
      have hh := (le_div_iff₀ (show 0 < 6*(C+1) by positivity)).1 hds
      nlinarith only [hh,hδ.le]
    obtain ⟨hT,htail⟩ := htails δ hδ hd0
    exact moving_endpoint_linear11 m q k T ℓ C δ hq hC hk hℓ hδ hdhalf hdsmall ha hS hT htail
  · intro τ hτ ha hb
    let δ := min δ₀ (min (1/2) (τ/(16*(C+1))))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hd0 : δ ≤ δ₀ := min_le_left _ _
    have hdhalf : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hds : δ ≤ τ/(16*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hdsmall : 8*C*δ ≤ τ/2 := by
      have hh := (le_div_iff₀ (show 0 < 16*(C+1) by positivity)).1 hds
      nlinarith only [hh,hδ.le]
    obtain ⟨hT,htail⟩ := htails δ hδ hd0
    exact moving_endpoint_gaussian11 m q k T τ C δ hq hC hτ hk hδ hdhalf hdsmall ha hAre hb hS hT htail

end
end Borcea

#print axioms Borcea.arrayF_continuous11
#print axioms Borcea.scaled_arrayF_limit11
#print axioms Borcea.linear_arrayF_limit11
#print axioms Borcea.arrayF_negative_bound11
#print axioms Borcea.scaled_cutoff_integral11
#print axioms Borcea.linear_local_integral_limit11
#print axioms Borcea.moving_endpoint_linear11

#print axioms Borcea.gaussEnvelope_integrable11
#print axioms Borcea.gaussEnvelope_nonneg11
#print axioms Borcea.gauss_exponent_bound11
#print axioms Borcea.gaussKernel_norm11
#print axioms Borcea.gaussMoment_pointwise11
#print axioms Borcea.gaussMoment_integrable11
#print axioms Borcea.gaussMoment_bound11
#print axioms Borcea.gaussKernel_deriv11
#print axioms Borcea.gaussMoment_identities11
#print axioms Borcea.gaussMoment_large_bound11
#print axioms Borcea.gaussMoment_nonzero11
#print axioms Borcea.gaussErrorEnvelope_integrable11
#print axioms Borcea.gaussCutoff_pointwise11
#print axioms Borcea.gaussCutoff_integral11
#print axioms Borcea.gauss_local_approximation11
#print axioms Borcea.gaussMoment_limit11
#print axioms Borcea.gaussModel_bounded_impossible11
#print axioms Borcea.gaussModel_divergence11
#print axioms Borcea.moving_endpoint_gaussian11
#print axioms Borcea.moving_endpoint_complete11
