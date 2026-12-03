import Borcea.Step6

open scoped BigOperators
open Polynomial

namespace Borcea

noncomputable section

/-! Maximizing centres and direction balance (Section 5.1).
    No additional axioms or sorry placeholders are used.
    This file is a candidate script pending a local Lean build. -/

private theorem fin_univ_ne7 {m : ℕ} (hm : 0 < m) :
    (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Distance to a nonempty finite labelled family. -/
def minDistance7 {m : ℕ} (hm : 0 < m) (d : Fin m → ℂ) (c : ℂ) : ℝ :=
  Finset.univ.inf' (fin_univ_ne7 hm) (fun i => ‖d i - c‖)

theorem minDistance7_le {m : ℕ} (hm : 0 < m) (d : Fin m → ℂ)
    (c : ℂ) (i : Fin m) : minDistance7 hm d c ≤ ‖d i - c‖ := by
  unfold minDistance7
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem minDistance7_attained {m : ℕ} (hm : 0 < m) (d : Fin m → ℂ)
    (c : ℂ) : ∃ i : Fin m, minDistance7 hm d c = ‖d i - c‖ := by
  unfold minDistance7
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (fin_univ_ne7 hm)
    (fun i => ‖d i - c‖)
  exact ⟨i, hi⟩

theorem norm_sub_centre_le7 (z b c : ℂ) :
    ‖z - b‖ ≤ ‖z - c‖ + ‖b - c‖ := by
  calc
    ‖z - b‖ = ‖(z - c) + (c - b)‖ := by congr 1 <;> ring
    _ ≤ ‖z - c‖ + ‖c - b‖ := norm_add_le _ _
    _ = _ := by rw [norm_sub_rev c b]

/-- The finite minimum is 1-Lipschitz, in one-sided form. -/
theorem minDistance7_lipschitz {m : ℕ} (hm : 0 < m) (d : Fin m → ℂ)
    (b c : ℂ) : minDistance7 hm d b ≤ minDistance7 hm d c + ‖b - c‖ := by
  obtain ⟨i, hi⟩ := minDistance7_attained hm d c
  calc
    minDistance7 hm d b ≤ ‖d i - b‖ := minDistance7_le hm d b i
    _ ≤ ‖d i - c‖ + ‖b - c‖ := norm_sub_centre_le7 _ _ _
    _ = _ := by rw [hi]

theorem minDistance7_continuous {m : ℕ} (hm : 0 < m) (d : Fin m → ℂ) :
    Continuous (minDistance7 hm d) := by
  unfold minDistance7
  apply Continuous.finset_inf'_apply
  intro i hi
  fun_prop

theorem otherBudget_continuous7 {m : ℕ} (y : Fin m → ℂ) :
    Continuous (otherBudget y) := by
  unfold otherBudget
  exact continuous_finset_sum _ (fun i _ => by fun_prop)

/-- Abstract version of the maximizing-centre objective. -/
def centreObjective7 {m : ℕ} (hm : 0 < m) (d y : Fin m → ℂ) (c : ℂ) : ℝ :=
  minDistance7 hm d c - otherBudget y c

theorem centreObjective7_continuous {m : ℕ} (hm : 0 < m) (d y : Fin m → ℂ) :
    Continuous (centreObjective7 hm d y) :=
  (minDistance7_continuous hm d).sub (otherBudget_continuous7 y)

/-- The budget grows at least linearly, with slope equal to its number of roots. -/
theorem otherBudget_coercive7 {m : ℕ} (y : Fin m → ℂ) (c : ℂ) :
    (m : ℝ) * ‖c‖ - otherBudget y 0 ≤ otherBudget y c := by
  have hi (i : Fin m) : ‖c‖ - ‖y i‖ ≤ ‖y i - c‖ := by
    have h := norm_sub_centre_le7 c 0 (y i)
    rw [sub_zero, norm_sub_rev c (y i), zero_sub, norm_neg] at h
    linarith
  unfold otherBudget
  calc
    (m : ℝ) * ‖c‖ - (∑ i, ‖y i - 0‖) =
        ∑ i : Fin m, (‖c‖ - ‖y i‖) := by
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hi i)

/-- A quantitative coercivity estimate: Phi(c) ≤ C -(m-1)|c|. -/
theorem centreObjective7_upper {m : ℕ} (hm : 0 < m) (d y : Fin m → ℂ)
    (c : ℂ) : centreObjective7 hm d y c ≤
      minDistance7 hm d 0 + otherBudget y 0 - ((m : ℝ) - 1) * ‖c‖ := by
  have h1 := minDistance7_lipschitz hm d c 0
  rw [sub_zero] at h1
  have h2 := otherBudget_coercive7 y c
  unfold centreObjective7
  linarith

/-- For m ≥ 2 the objective attains a global maximum. -/
theorem exists_maximizing_centre7 {m : ℕ} (hm : 2 ≤ m) (d y : Fin m → ℂ) :
    ∃ c : ℂ, ∀ b : ℂ,
      centreObjective7 (by omega : 0 < m) d y b ≤
      centreObjective7 (by omega : 0 < m) d y c := by
  let hp : 0 < m := by omega
  let R : ℝ := 2 * otherBudget y 0 + 1
  have hR : 0 ≤ R := by
    dsimp [R]
    have := otherBudget_nonneg_step6 y 0
    linarith
  have hmR : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall] using hR
  obtain ⟨c, hc, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
      ⟨0, hzero⟩ (centreObjective7_continuous hp d y).continuousOn
  refine ⟨c, ?_⟩
  intro b
  by_cases hb : b ∈ Metric.closedBall (0 : ℂ) R
  · exact hmax hb
  · have hbR : R < ‖b‖ := by
      apply lt_of_not_ge
      intro h
      apply hb
      simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have hprod : ‖b‖ ≤ ((m : ℝ) - 1) * ‖b‖ := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m : ℝ) - 1 by linarith)
        (norm_nonneg b)
      simpa only [one_mul] using h
    have hupper := centreObjective7_upper hp d y b
    have h0 : centreObjective7 hp d y b ≤ centreObjective7 hp d y 0 := by
      unfold centreObjective7 at hupper ⊢
      dsimp [R] at hbR
      linarith
    exact h0.trans (hmax hzero)

/-- A centre is an approximate minimizer of the other-root distance budget. -/
def RelaxedCentre7 {m : ℕ} (y : Fin m → ℂ) (c : ℂ) : Prop :=
  ∀ b : ℂ, otherBudget y c ≤ otherBudget y b + ‖b - c‖

/-- Maximization implies approximate minimization with slope one. -/
theorem maximizing_relaxed7 {m : ℕ} (hm : 0 < m) (d y : Fin m → ℂ) (c : ℂ)
    (hmax : ∀ b, centreObjective7 hm d y b ≤ centreObjective7 hm d y c) :
    RelaxedCentre7 y c := by
  intro b
  have h1 := hmax b
  have h2 := minDistance7_lipschitz hm d c b
  rw [norm_sub_rev c b] at h2
  unfold centreObjective7 at h1
  linarith

/-- Every critical point occurs in a critical factorization. -/
theorem factorization_covers_critical7 {m : ℕ} (a : ℂ) (y w : Fin m → ℂ)
    (hf : CriticalFactorization a y w) (q : ℂ) (hq : Critical a y q) :
    ∃ i : Fin m, w i = q := by
  classical
  unfold Critical at hq
  unfold CriticalFactorization at hf
  rw [hf] at hq
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X] at hq
  have hz := (mul_eq_zero.mp hq).resolve_left (degree_complex_ne_zero m)
  by_contra! h
  have hn : (∏ i : Fin m, (q - w i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (Ne.symm (h i))
  exact hn hz

/-- The actual finite family used in Phi consists of transformed critical points. -/
def criticalSites7 {m : ℕ} (a : ℂ) (w : Fin m → ℂ) : Fin m → ℂ :=
  fun j => ((m : ℂ) + 1) * w j - (m : ℂ) * a

/-- The sign of Phi characterizes a strict Gershgorin counterexample. -/
theorem objective_pos_iff_counterexample7 {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y w : Fin m → ℂ) (hf : CriticalFactorization a y w) (c : ℂ) :
    0 < centreObjective7 hm (criticalSites7 a w) y c ↔ ¬ GershgorinAt a y c := by
  constructor
  · intro hpos hg
    obtain ⟨q, hq, hb⟩ := hg
    obtain ⟨j, hj⟩ := factorization_covers_critical7 a y w hf q hq
    have hmin := minDistance7_le hm (criticalSites7 a w) c j
    unfold criticalSites7 at hmin
    rw [hj] at hmin
    unfold centreObjective7 at hpos
    unfold criticalSites7 at hpos
    linarith only [hpos, hmin, hb]
  · intro hbad
    obtain ⟨j, hj⟩ := minDistance7_attained hm (criticalSites7 a w) c
    have hs := (not_gershgorinAt_iff a y c).mp hbad (w j)
      (critical_of_factorization a y w hf j)
    unfold centreObjective7
    rw [hj]
    unfold criticalSites7
    linarith

/-- Every counterexample can be taken at a relaxed centre. -/
theorem exists_relaxed_counterexample7 {m : ℕ} (hm : 2 ≤ m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (hbad : ¬ GershgorinAt a y c) :
    ∃ b : ℂ, ¬ GershgorinAt a y b ∧ RelaxedCentre7 y b := by
  let hp : 0 < m := by omega
  obtain ⟨w, hf⟩ := exists_critical_factorization a y
  obtain ⟨b, hb⟩ := exists_maximizing_centre7 hm (criticalSites7 a w) y
  have hpos := (objective_pos_iff_counterexample7 hp a y w hf c).mpr hbad
  have hposb := hpos.trans_le (hb c)
  exact ⟨b, (objective_pos_iff_counterexample7 hp a y w hf b).mp hposb,
    maximizing_relaxed7 hp (criticalSites7 a w) y b hb⟩

/-- Relaxed-centre property is invariant under affine similarities. -/
theorem relaxedCentre_affine7 {m : ℕ} (y : Fin m → ℂ) (c s t : ℂ)
    (hs : s ≠ 0) (hc : RelaxedCentre7 y c) :
    RelaxedCentre7 (fun i => affinePoint s t (y i)) (affinePoint s t c) := by
  intro v
  let b : ℂ := (v - t) / s
  have hb : affinePoint s t b = v := by
    dsimp [affinePoint, b]
    field_simp [hs] <;> ring
  rw [← hb, otherBudget_affine, otherBudget_affine, affine_difference, norm_mul,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (hc b) (norm_nonneg s)

/-- Geometrically normalized counterexample, retaining the relaxed centre. -/
def RelaxedNormalizedGC7 (m : ℕ) : Prop :=
  ∃ (a : ℝ) (y : Fin m → ℂ), 0 ≤ a ∧
    otherBudget y 0 = (m : ℝ) + 1 ∧
    (∀ w : ℂ, Critical (a : ℂ) y w → 1 < ‖gcCentre m (a : ℂ) - w‖) ∧
    RelaxedCentre7 y 0

theorem normalize_relaxed_counterexample7 {m : ℕ} (hm : 0 < m)
    (a : ℂ) (y : Fin m → ℂ) (c : ℂ) (hbad : ¬ GershgorinAt a y c)
    (hc : RelaxedCentre7 y c) : RelaxedNormalizedGC7 m := by
  have hb := gc_counterexample_budget_pos hm a y c hbad
  let R : ℝ := ((m : ℝ) + 1) / otherBudget y c
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (by positivity) hb
  obtain ⟨s, hs, hsnorm, hsreal⟩ := exists_normalizing_scalar (a - c) R hR
  let t : ℂ := -(s * c)
  let A : ℝ := R * ‖a - c‖
  let Y : Fin m → ℂ := fun i => affinePoint s t (y i)
  have hc0 : affinePoint s t c = 0 := by simp [affinePoint, t]
  have ha : affinePoint s t a = (A : ℂ) := by
    calc
      affinePoint s t a = s * (a - c) := by dsimp [affinePoint, t]; ring
      _ = (A : ℂ) := hsreal
  have hB : otherBudget Y 0 = (m : ℝ) + 1 := by
    calc
      otherBudget Y 0 = otherBudget Y (affinePoint s t c) := by rw [hc0]
      _ = ‖s‖ * otherBudget y c := otherBudget_affine y c s t
      _ = (m : ℝ) + 1 := by
        rw [hsnorm]
        dsimp [R]
        exact div_mul_cancel₀ _ (ne_of_gt hb)
  have hbad' : ¬ GershgorinAt (A : ℂ) Y 0 := by
    intro h
    apply hbad
    apply (gershgorin_affine_iff a y c s t hs).mp
    rw [ha, hc0]
    exact h
  have hrel := relaxedCentre_affine7 y c s t hs hc
  rw [hc0] at hrel
  exact ⟨A, Y, mul_nonneg hR.le (norm_nonneg _), hB,
    normalized_exclusion (A : ℂ) Y hB hbad', hrel⟩

theorem not_gcDegree_iff_relaxed_normalized7 {m : ℕ} (hm : 2 ≤ m) :
    ¬ GCdegree m ↔ RelaxedNormalizedGC7 m := by
  classical
  constructor
  · intro hbad
    by_contra hnorm
    apply hbad
    intro a y c
    by_contra hlocal
    obtain ⟨b, hb, hrel⟩ := exists_relaxed_counterexample7 hm a y c hlocal
    exact hnorm (normalize_relaxed_counterexample7 (by omega) a y b hb hrel)
  · rintro ⟨a, y, ha, hb, hex, _⟩
    exact normalized_counterexample_not_gcDegree ⟨a, y, ha, hb, hex⟩

/-! Direction balance, using an elementary quadratic upper bound instead
    of differentiating the norm. -/

/-- Unit direction, with the value zero at the origin. -/
def unitDirection7 (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem unitDirection_zero7 : unitDirection7 0 = 0 := by simp [unitDirection7]

theorem unitDirection_norm7 {z : ℂ} (hz : z ≠ 0) : ‖unitDirection7 z‖ = 1 := by
  have hp := norm_pos_iff.mpr hz
  rw [unitDirection7, Complex.norm_div, Complex.norm_of_nonneg hp.le,
    div_self (ne_of_gt hp)]

/-- The real Euclidean inner product in complex coordinates. -/
def dot7 (z u : ℂ) : ℝ := z.re * u.re + z.im * u.im

theorem dot_self7 (z : ℂ) : dot7 z z = ‖z‖ ^ 2 := by
  rw [dot7, Complex.sq_norm, Complex.normSq_apply]

theorem dot_real_mul7 (r : ℝ) (z u : ℂ) : dot7 ((r : ℂ) * z) u = r * dot7 z u := by
  simp [dot7, Complex.mul_re, Complex.mul_im] <;> ring

theorem dot_real_mul_right7 (r : ℝ) (z u : ℂ) : dot7 z ((r : ℂ) * u) = r * dot7 z u := by
  simp [dot7, Complex.mul_re, Complex.mul_im] <;> ring

theorem dot_sum7 {m : ℕ} (z : Fin m → ℂ) (u : ℂ) :
    dot7 (∑ i, z i) u = ∑ i, dot7 (z i) u := by
  simp [dot7, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib, Finset.sum_mul]

theorem unitDirection_scale7 (z : ℂ) :
    unitDirection7 z = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
  simp [unitDirection7, div_eq_mul_inv, mul_comm]

theorem dot_direction_self7 {z : ℂ} (hz : z ≠ 0) : dot7 z (unitDirection7 z) = ‖z‖ := by
  rw [unitDirection_scale7, dot_real_mul_right7, dot_self7]
  have hp : ‖z‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hz)
  field_simp [hp] <;> ring

/-- Squared distance in the direction u. -/
theorem norm_sq_displaced7 (z u : ℂ) (t : ℝ) :
    ‖z - (t : ℂ) * u‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * dot7 z u + t ^ 2 * ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, dot7]
  ring

/-- An upper tangent bound for the norm, with a quadratic error. -/
theorem directional_norm_upper7 {z u : ℂ} (hz : z ≠ 0) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖z - (t : ℂ) * u‖ ≤ ‖z‖ - t * dot7 (unitDirection7 z) u + t ^ 2 / (2 * ‖z‖) := by
  have hr := norm_pos_iff.mpr hz
  have hs := norm_sq_displaced7 z u t
  rw [hu] at hs
  have hsq := sq_nonneg (‖z - (t : ℂ) * u‖ - ‖z‖)
  have hd : dot7 (unitDirection7 z) u = ‖z‖⁻¹ * dot7 z u := by
    rw [unitDirection_scale7, dot_real_mul7]
  have hd' : ‖z‖ * dot7 (unitDirection7 z) u = dot7 z u := by
    rw [hd]
    field_simp [ne_of_gt hr] <;> ring
  have hden : 0 < 2 * ‖z‖ := by positivity
  have he : (2 * ‖z‖) * (t ^ 2 / (2 * ‖z‖)) = t ^ 2 := by
    field_simp [ne_of_gt hr] <;> ring
  have hmult : 2 * t * (‖z‖ * dot7 (unitDirection7 z) u) =
      2 * t * dot7 z u := by rw [hd']
  have hlinear : (2 * ‖z‖) * ‖z - (t : ℂ) * u‖ ≤
      (2 * ‖z‖) * (‖z‖ - t * dot7 (unitDirection7 z) u + t ^ 2 / (2 * ‖z‖)) := by
    nlinarith [hmult]
  by_contra! hbad
  exact (not_lt_of_ge hlinear) (mul_lt_mul_of_pos_left hbad hden)

/-- Number of zero roots, represented as a real sum of indicators. -/
def zeroCount7 {m : ℕ} (y : Fin m → ℂ) : ℝ := by
  classical
  exact ∑ i, if y i = 0 then 1 else 0

/-- Sum of the coefficients in the quadratic remainder. -/
def directionError7 {m : ℕ} (y : Fin m → ℂ) : ℝ := by
  classical
  exact ∑ i, if y i = 0 then 0 else 1 / (2 * ‖y i‖)

theorem zeroCount_nonneg7 {m : ℕ} (y : Fin m → ℂ) : 0 ≤ zeroCount7 y := by
  unfold zeroCount7
  apply Finset.sum_nonneg
  intro i hi
  split <;> norm_num

theorem directionError_nonneg7 {m : ℕ} (y : Fin m → ℂ) : 0 ≤ directionError7 y := by
  unfold directionError7
  apply Finset.sum_nonneg
  intro i hi
  split <;> positivity

theorem budget_direction_upper7 {m : ℕ} (y : Fin m → ℂ) (u : ℂ)
    (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    otherBudget y ((t : ℂ) * u) ≤ otherBudget y 0 -
      t * dot7 (∑ i, unitDirection7 (y i)) u + t * zeroCount7 y + t ^ 2 * directionError7 y := by
  classical
  have h (i : Fin m) : ‖y i - (t : ℂ) * u‖ ≤
      ‖y i‖ - t * dot7 (unitDirection7 (y i)) u +
      t * (if y i = 0 then (1 : ℝ) else 0) +
      t ^ 2 * (if y i = 0 then 0 else 1 / (2 * ‖y i‖)) := by
    by_cases hz : y i = 0
    · simp [hz, unitDirection_zero7, dot7, hu, abs_of_nonneg ht]
    · have hh := directional_norm_upper7 hz hu t
      simpa [hz, div_eq_mul_inv] using hh
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => h i)
  unfold otherBudget zeroCount7 directionError7
  rw [dot_sum7]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simpa using hs

/-- The uncorrected directions have sum of norm at most 1 + number of zero roots. -/
theorem relaxed_direction_bound7 {m : ℕ} (y : Fin m → ℂ)
    (hrel : RelaxedCentre7 y 0) :
    ‖∑ i, unitDirection7 (y i)‖ ≤ 1 + zeroCount7 y := by
  let S : ℂ := ∑ i, unitDirection7 (y i)
  change ‖S‖ ≤ 1 + zeroCount7 y
  by_contra! hbad
  have hzero := zeroCount_nonneg7 y
  have hs : S ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hbad
    linarith
  let u := unitDirection7 S
  have hu : ‖u‖ = 1 := unitDirection_norm7 hs
  have hd : dot7 S u = ‖S‖ := dot_direction_self7 hs
  let E := directionError7 y
  have hE : 0 ≤ E := directionError_nonneg7 y
  let gap : ℝ := ‖S‖ - (1 + zeroCount7 y)
  have hg : 0 < gap := by dsimp [gap]; linarith
  let t : ℝ := gap / (2 * (E + 1))
  have ht : 0 < t := by dsimp [t]; exact div_pos hg (by linarith)
  have hupper := budget_direction_upper7 y u hu t ht.le
  change otherBudget y ((t : ℂ) * u) ≤ otherBudget y 0 - t * dot7 S u +
    t * zeroCount7 y + t ^ 2 * E at hupper
  rw [hd] at hupper
  have hlower := hrel ((t : ℂ) * u)
  rw [sub_zero, norm_mul, Complex.norm_of_nonneg ht.le, hu, mul_one] at hlower
  have hcontra : t * gap ≤ t ^ 2 * E := by
    dsimp [gap]
    nlinarith
  have htgap : t * (2 * (E + 1)) = gap := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by linarith)
  have hstrict : t ^ 2 * E < t * gap := by
    have hp := mul_pos ht ht
    have hp2 := mul_nonneg (sq_nonneg t) hE
    have hmul : t * (t * (2 * (E + 1))) = t * gap := by rw [htgap]
    nlinarith [hmul]
  exact (not_lt_of_ge hcontra) hstrict


/-- At a relaxed centre one can choose directions at zero roots so that
    the total direction has modulus at most one, as required in (5.2). -/
theorem relaxed_full_direction_balance7 {m : ℕ} (y : Fin m → ℂ)
    (hrel : RelaxedCentre7 y 0) :
    ∃ v : Fin m → ℂ, (∀ i, y i ≠ 0 → v i = unitDirection7 (y i)) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ ‖∑ i, v i‖ ≤ 1 := by
  classical
  let S : ℂ := ∑ i, unitDirection7 (y i)
  have hbound : ‖S‖ ≤ 1 + zeroCount7 y := relaxed_direction_bound7 y hrel
  by_cases hS : ‖S‖ ≤ 1
  · refine ⟨fun i => unitDirection7 (y i), fun i _ => rfl, ?_, hS⟩
    intro i
    by_cases hi : y i = 0
    · simp [hi, unitDirection_zero7]
    · rw [unitDirection_norm7 hi]
  · have hgt : 1 < ‖S‖ := lt_of_not_ge hS
    have hl : 0 < zeroCount7 y := by linarith
    have hs : S ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hgt
      linarith
    let q : ℝ := (‖S‖ - 1) / zeroCount7 y
    have hq0 : 0 ≤ q := div_nonneg (by linarith) hl.le
    have hq1 : q ≤ 1 := by
      dsimp [q]
      apply (div_le_iff₀ hl).2
      linarith
    let u : ℂ := unitDirection7 S
    have hu : ‖u‖ = 1 := unitDirection_norm7 hs
    let v : Fin m → ℂ := fun i =>
      if y i = 0 then -((q : ℂ) * u) else unitDirection7 (y i)
    refine ⟨v, ?_, ?_, ?_⟩
    · intro i hi
      simp [v, hi]
    · intro i
      by_cases hi : y i = 0
      · simpa only [v, if_pos hi, norm_neg, norm_mul, Complex.norm_of_nonneg hq0, hu, mul_one] using hq1
      · simp [v, hi, unitDirection_norm7 hi]
    · have hv (i : Fin m) : v i = unitDirection7 (y i) -
          (((if y i = 0 then 1 else 0 : ℝ) : ℂ) * ((q : ℂ) * u)) := by
        by_cases hi : y i = 0 <;> simp [v, hi, unitDirection_zero7]
      have hqeq : zeroCount7 y * q = ‖S‖ - 1 := by
        dsimp [q]
        field_simp [ne_of_gt hl] <;> ring
      have hcast : (zeroCount7 y : ℂ) * (q : ℂ) = ((‖S‖ - 1 : ℝ) : ℂ) := by
        exact_mod_cast hqeq
      have hnormcast : (‖S‖ : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (norm_pos_iff.mpr hs))
      have hSu : (‖S‖ : ℂ) * u = S := by
        dsimp [u, unitDirection7]
        field_simp [hnormcast] <;> ring
      have hsum : (∑ i, v i) = u := by
        simp_rw [hv]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
        change S - (zeroCount7 y : ℂ) * ((q : ℂ) * u) = u
        rw [← mul_assoc, hcast]
        calc
          S - ((‖S‖ - 1 : ℝ) : ℂ) * u =
              (‖S‖ : ℂ) * u - ((‖S‖ - 1 : ℝ) : ℂ) * u := by rw [hSu]
          _ = u := by push_cast; ring
      rw [hsum, hu]

/-- The normalized counterexample predicate now includes the exact balance
    condition of the manuscript, without requiring differentiability at zero roots. -/
def BalancedNormalizedGC7 (m : ℕ) : Prop :=
  ∃ (a : ℝ) (y : Fin m → ℂ) (v : Fin m → ℂ), 0 ≤ a ∧
    otherBudget y 0 = (m : ℝ) + 1 ∧
    (∀ w : ℂ, Critical (a : ℂ) y w → 1 < ‖gcCentre m (a : ℂ) - w‖) ∧
    (∀ i, y i ≠ 0 → v i = unitDirection7 (y i)) ∧
    (∀ i, ‖v i‖ ≤ 1) ∧ ‖∑ i, v i‖ ≤ 1

theorem not_gcDegree_iff_balanced_normalized7 {m : ℕ} (hm : 2 ≤ m) :
    ¬ GCdegree m ↔ BalancedNormalizedGC7 m := by
  constructor
  · intro hbad
    obtain ⟨a, y, ha, hb, hex, hrel⟩ :=
      (not_gcDegree_iff_relaxed_normalized7 hm).mp hbad
    obtain ⟨v, hv, hvnorm, hsum⟩ := relaxed_full_direction_balance7 y hrel
    exact ⟨a, y, v, ha, hb, hex, hv, hvnorm, hsum⟩
  · rintro ⟨a, y, v, ha, hb, hex, _, _, _⟩
    exact normalized_counterexample_not_gcDegree ⟨a, y, ha, hb, hex⟩

end
end Borcea

#print axioms Borcea.minDistance7_le
#print axioms Borcea.minDistance7_attained
#print axioms Borcea.norm_sub_centre_le7
#print axioms Borcea.minDistance7_lipschitz
#print axioms Borcea.minDistance7_continuous
#print axioms Borcea.otherBudget_continuous7
#print axioms Borcea.centreObjective7_continuous
#print axioms Borcea.otherBudget_coercive7
#print axioms Borcea.centreObjective7_upper
#print axioms Borcea.exists_maximizing_centre7
#print axioms Borcea.maximizing_relaxed7
#print axioms Borcea.factorization_covers_critical7
#print axioms Borcea.objective_pos_iff_counterexample7
#print axioms Borcea.exists_relaxed_counterexample7
#print axioms Borcea.relaxedCentre_affine7
#print axioms Borcea.normalize_relaxed_counterexample7
#print axioms Borcea.not_gcDegree_iff_relaxed_normalized7
#print axioms Borcea.unitDirection_zero7
#print axioms Borcea.unitDirection_norm7
#print axioms Borcea.dot_self7
#print axioms Borcea.dot_real_mul7
#print axioms Borcea.dot_real_mul_right7
#print axioms Borcea.dot_sum7
#print axioms Borcea.unitDirection_scale7
#print axioms Borcea.dot_direction_self7
#print axioms Borcea.norm_sq_displaced7
#print axioms Borcea.directional_norm_upper7
#print axioms Borcea.zeroCount_nonneg7
#print axioms Borcea.directionError_nonneg7
#print axioms Borcea.budget_direction_upper7
#print axioms Borcea.relaxed_direction_bound7

#print axioms Borcea.relaxed_full_direction_balance7
#print axioms Borcea.not_gcDegree_iff_balanced_normalized7
