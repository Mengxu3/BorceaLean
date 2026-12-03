import Borcea.Step14
import Borcea.Targets

open scoped BigOperators Topology
open Filter Set Polynomial

namespace Borcea
noncomputable section
set_option maxHeartbeats 3000000
set_option maxErrors 1000

/-! Step 15: full candidate script, including the unconditional large-degree
Gershgorin and Borcea theorem statements. No new axioms or admitted proofs.
The macro compactness argument, finite permanent identity, strict root
branch and quantitative two-root boundary branch are included. This file
has not been compiled; the final theorem and every dependency must pass
Lean's kernel and the axiom audit before any formal verification is claimed. -/

-- The sum of the moduli of the other roots is exactly the degree.
theorem Counterexample12.root_budget15 (d : Counterexample12) :
    (∑ i, ‖d.y i‖) = (d.m:ℝ)+1 := by
  simpa [otherBudget] using d.budget

theorem Counterexample12.root_bound15 (d : Counterexample12) (i : Fin d.m) :
    ‖d.y i‖ ≤ (d.m:ℝ)+1 := by
  rw [← d.root_budget15]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (d.y j)) (Finset.mem_univ i)

-- Derivative of the other-root factor at a point off all its roots.
theorem log_derivative_other15 {m : ℕ} (y : Fin m → ℂ) (z : ℂ)
    (hn : ∀ i, z-y i ≠ 0) :
    (derivative (∏ i, (X-C (y i)))).eval z =
      (∑ i, (z-y i)⁻¹)*(∏ i, (z-y i)) := by
  classical
  rw [derivative_finset_linear8B Finset.univ y]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (∏ j ∈ Finset.univ.erase i, (z-y j))*(z-y i) = ∏ j, (z-y j) :=
    Finset.prod_erase_mul _ _ hi
  rw [← hp]
  field_simp [hn i] <;> ring

theorem critical_of_reciprocal15 {m : ℕ} (a z : ℂ) (y : Fin m → ℂ)
    (hn : ∀ i, z-y i ≠ 0) (he : 1+(z-a)*(∑ i, (z-y i)⁻¹)=0) :
    Critical a y z := by
  unfold Critical targetPolynomial
  rw [Polynomial.derivative_mul]
  simp only [Polynomial.derivative_X_sub_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_mul]
  rw [log_derivative_other15 y z hn]
  calc
    _ = (1+(z-a)*(∑ i, (z-y i)⁻¹))*(∏ i, (z-y i)) := by ring
    _ = 0 := by rw [he,zero_mul]

namespace Counterexample12

-- Exact critical equation around the Gershgorin centre. Multiplication by
-- the evaluation point removes the leading reciprocal term.
def farF15 (d : Counterexample12) (t : ℂ) : ℂ :=
  t+(∑ i, ((d.h:ℂ)+t-(d.a:ℂ))*d.y i/((d.h:ℂ)+t-d.y i))/((d.m:ℂ)+1)

def farD15 (d : Counterexample12) (t : ℂ) : ℂ :=
  1+(∑ i, d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2))/((d.m:ℂ)+1)

theorem centre_identity15 (d : Counterexample12) :
    ((d.m:ℝ)+1)*d.h=(d.m:ℝ)*d.a := by
  unfold h realCentre8
  field_simp [show (d.m:ℝ)+1 ≠ 0 by positivity] <;> ring

theorem centre_gap_exact15 (d : Counterexample12) : d.a-d.h=d.h/(d.m:ℝ) := by
  apply (eq_div_iff d.mRpos.ne').2
  nlinarith only [d.centre_identity15]

theorem farF_deriv15 (d : Counterexample12) (t : ℂ)
    (hn : ∀ i, (d.h:ℂ)+t-d.y i ≠ 0) : HasDerivAt d.farF15 (d.farD15 t) t := by
  have hp (i : Fin d.m) : HasDerivAt
      (fun z : ℂ => ((d.h:ℂ)+z-(d.a:ℂ))*d.y i/((d.h:ℂ)+z-d.y i))
      (d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2)) t := by
    have h1 := (((hasDerivAt_id' t).const_add (d.h:ℂ)).sub_const (d.a:ℂ)).mul_const (d.y i)
    have h2 := ((hasDerivAt_id' t).const_add (d.h:ℂ)).sub_const (d.y i)
    convert h1.div h2 (hn i) using 1 <;> ring
  have hs := finset_hasDerivAt_sum14 Finset.univ
    (fun i : Fin d.m => fun z : ℂ => ((d.h:ℂ)+z-(d.a:ℂ))*d.y i/((d.h:ℂ)+z-d.y i))
    (fun i => d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2)) t (fun i _ => hp i)
  exact (hasDerivAt_id' t).add (hs.div_const _)

theorem farF_critical15 (d : Counterexample12) (t : ℂ)
    (hz : (d.h:ℂ)+t ≠ 0) (hn : ∀ i, (d.h:ℂ)+t-d.y i ≠ 0)
    (hf : d.farF15 t=0) : Critical (d.a:ℂ) d.y ((d.h:ℂ)+t) := by
  let z : ℂ := (d.h:ℂ)+t
  let N : ℂ := (d.m:ℂ)+1
  have hc : N*(d.h:ℂ)=(d.m:ℂ)*(d.a:ℂ) := by
    dsimp [N]
    exact_mod_cast d.centre_identity15
  have hs : z*(∑ i, (z-d.y i)⁻¹)=(d.m:ℂ)+∑ i,d.y i/(z-d.y i) := by
    rw [Finset.mul_sum]
    have hp (i : Fin d.m) : z*(z-d.y i)⁻¹=1+d.y i/(z-d.y i) := by
      field_simp [show z-d.y i ≠ 0 from hn i] <;> ring
    simp_rw [hp,Finset.sum_add_distrib]
    simp
  have hF : N*t+(z-(d.a:ℂ))*(∑ i,d.y i/(z-d.y i))=0 := by
    have h := congrArg (fun x : ℂ => N*x) hf
    change N*(t+(∑ i, (z-(d.a:ℂ))*d.y i/(z-d.y i))/N)=N*0 at h
    have hh : ∑ i,(z-(d.a:ℂ))*d.y i/(z-d.y i) =
        (z-(d.a:ℂ))*(∑ i,d.y i/(z-d.y i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh] at h
    have hcanc : N*(((z-(d.a:ℂ))*(∑ i,d.y i/(z-d.y i)))/N) =
        (z-(d.a:ℂ))*(∑ i,d.y i/(z-d.y i)) := by
      field_simp [show N ≠ 0 from degree_complex_ne_zero d.m]
    rw [mul_add,hcanc,mul_zero] at h
    exact h
  apply critical_of_reciprocal15 _ _ _ hn
  apply (mul_eq_zero.mp (show z*(1+(z-(d.a:ℂ))*(∑ i,(z-d.y i)⁻¹))=0 from ?_)).resolve_left hz
  calc
    _ = z+(z-(d.a:ℂ))*(z*(∑ i,(z-d.y i)⁻¹)) := by ring
    _ = z+(z-(d.a:ℂ))*((d.m:ℂ)+∑ i,d.y i/(z-d.y i)) := by rw [hs]
    _ = N*t+(z-(d.a:ℂ))*(∑ i,d.y i/(z-d.y i)) := by dsimp [z,N] at hc ⊢; linear_combination hc
    _ = 0 := hF

-- A finite quantitative exclusion, valid without taking a limit.
theorem far_criterion15 (d : Counterexample12) (D : ℝ) (hD : 0 < D)
    (hsep : (d.m:ℝ)+1+1+D ≤ d.h)
    (hval : d.h/(d.m:ℝ) ≤ D/2)
    (hder : d.a+((d.m:ℝ)+1) ≤ D^2/2) : False := by
  let N : ℝ := (d.m:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNC : ‖(d.m:ℂ)+1‖=N := by simpa [N] using degree_norm d.m (1:ℂ)
  have hdist (t : ℂ) (ht : ‖t‖ ≤ 1) (i : Fin d.m) : D ≤ ‖(d.h:ℂ)+t-d.y i‖ := by
    have h1 := norm_add_le ((d.h:ℂ)+t-d.y i) (d.y i-t)
    rw [show (d.h:ℂ)+t-d.y i+(d.y i-t)=(d.h:ℂ) by ring,Complex.norm_of_nonneg d.hpos.le] at h1
    have h2 := norm_sub_le (d.y i) t
    linarith only [h1,h2,hsep,ht,d.root_bound15 i]
  have hn (t : ℂ) (ht : ‖t‖ ≤ 1) (i : Fin d.m) : (d.h:ℂ)+t-d.y i ≠ 0 :=
    norm_pos_iff.mp (hD.trans_le (hdist t ht i))
  have hcentre : ‖d.farF15 0‖ ≤ 1/2 := by
    have hp (i : Fin d.m) : ‖((d.h:ℂ)+0-(d.a:ℂ))*d.y i/((d.h:ℂ)+0-d.y i)‖ ≤ ‖d.y i‖/2 := by
      rw [norm_div,norm_mul,add_zero,norm_sub_rev (d.h:ℂ) (d.a:ℂ),← Complex.ofReal_sub,
        Complex.norm_of_nonneg (show 0 ≤ d.a-d.h by rw [d.centre_gap_exact15]; exact div_nonneg d.hpos.le d.mRpos.le),d.centre_gap_exact15]
      have hd := hdist 0 (by simp) i
      simp only [add_zero] at hd
      apply (div_le_iff₀ (hD.trans_le hd)).2
      calc
        _ ≤ (D/2)*‖d.y i‖ := mul_le_mul_of_nonneg_right hval (norm_nonneg _)
        _ = (‖d.y i‖/2)*D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    unfold farF15
    rw [zero_add,norm_div,hNC]
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ ∑ i, ‖((d.h:ℂ)+0-(d.a:ℂ))*d.y i/((d.h:ℂ)+0-d.y i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖d.y i‖/2 := Finset.sum_le_sum (fun i _ => hp i)
      _ = (1/2:ℝ)*N := by rw [← Finset.sum_div,d.root_budget15]; dsimp [N]; ring
  have hDbd (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖1-d.farD15 t‖ ≤ 1/2 := by
    have hp (i : Fin d.m) : ‖d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2)‖ ≤ ‖d.y i‖/2 := by
      have hd := hdist t ht i
      have hsq : D^2 ≤ ‖(d.h:ℂ)+t-d.y i‖^2 := by
        nlinarith only [hd,mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ ‖(d.h:ℂ)+t-d.y i‖+D by positivity)]
      have hna : ‖(d.a:ℂ)-d.y i‖ ≤ d.a+((d.m:ℝ)+1) := by
        have h := norm_sub_le (d.a:ℂ) (d.y i)
        rw [Complex.norm_of_nonneg d.apos.le] at h
        linarith only [h,d.root_bound15 i]
      rw [norm_div,norm_mul,norm_pow]
      apply (div_le_iff₀ (pow_pos (hD.trans_le hd) 2)).2
      calc
        _ ≤ ‖d.y i‖*(D^2/2) := mul_le_mul_of_nonneg_left (hna.trans hder) (norm_nonneg _)
        _ = (‖d.y i‖/2)*D^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    unfold farD15
    rw [show (1:ℂ)-(1+(∑ i,d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2))/((d.m:ℂ)+1))=
      -((∑ i,d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2))/((d.m:ℂ)+1)) by ring,
      norm_neg,norm_div,hNC]
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ ∑ i, ‖d.y i*((d.a:ℂ)-d.y i)/(((d.h:ℂ)+t-d.y i)^2)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖d.y i‖/2 := Finset.sum_le_sum (fun i _ => hp i)
      _ = (1/2:ℝ)*N := by rw [← Finset.sum_div,d.root_budget15]; dsimp [N]; ring
  have hball (t : ℂ) : t∈Metric.closedBall (0:ℂ) 1 ↔ ‖t‖ ≤ 1 := by simp [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨t,ht,hzero⟩ := contraction_zero14 d.farF15 d.farD15 0 1 (by norm_num)
    (fun t ht => d.farF_deriv15 t (hn t ((hball t).1 ht)))
    (fun t ht => hDbd t ((hball t).1 ht)) (by simpa using hcentre)
  have ht' := (hball t).1 ht
  have hz : (d.h:ℂ)+t ≠ 0 := by
    intro hz
    have he : t=-(d.h:ℂ) := by linear_combination hz
    rw [he,norm_neg,Complex.norm_of_nonneg d.hpos.le] at ht'
    linarith only [ht',hsep,d.mRpos,hD]
  have hc := d.farF_critical15 t hz (hn t ht') hzero
  obtain ⟨j,hj⟩ := factorization_covers_critical7 _ _ _ d.factor _ hc
  have hx := d.excluded j
  change 1 < ‖(d.h:ℂ)-d.w j‖ at hx
  rw [hj,show (d.h:ℂ)-((d.h:ℂ)+t)=-t by ring,norm_neg] at hx
  exact (not_lt_of_ge ht') hx

-- This weaker-than-optimal bound suffices for the compactness reduction;
-- no Rouché argument is needed merely to bound the possible scales.
theorem h_upper15 (d : Counterexample12) (hm : 4 ≤ d.m) : d.h < 16*((d.m:ℝ)+1) := by
  by_contra! hh
  have hmR : (4:ℝ) ≤ (d.m:ℝ) := by exact_mod_cast hm
  have ha : d.a ≤ 2*d.h := by
    have h := d.centre_gap_exact15
    have hd : d.h/(d.m:ℝ) ≤ d.h := (div_le_iff₀ d.mRpos).2 (by
      nlinarith only [mul_nonneg (show 0 ≤ (d.m:ℝ)-1 by linarith) d.hpos.le])
    linarith only [h,hd]
  apply d.far_criterion15 (d.h/2) (by linarith only [d.hpos])
  · linarith only [hh,hmR]
  · apply (div_le_iff₀ d.mRpos).2
    nlinarith only [mul_nonneg (show 0 ≤ (d.m:ℝ)-4 by linarith) d.hpos.le]
  · have hbig : 32 ≤ d.h := by linarith only [hh,hmR]
    nlinarith only [ha,hh,mul_nonneg (show 0 ≤ d.h-32 by linarith) d.hpos.le]

theorem k_lower15 (d : Counterexample12) (hm : 4 ≤ d.m) : (1/32:ℝ) ≤ d.k := by
  have hmR : (4:ℝ) ≤ (d.m:ℝ) := by exact_mod_cast hm
  have hh := d.h_upper15 hm
  have h : d.h ≤ 32*(d.m:ℝ) := by linarith only [hh,hmR]
  by_contra! hk
  have hlt := mul_lt_mul_of_pos_right hk d.hpos
  rw [d.k_h] at hlt
  linarith only [hlt,h]

end Counterexample12

-- A nonnegative real sequence either diverges or admits a convergent
-- subsequence. We use this twice, for h and for k.
theorem nonnegative_subseq15 (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) :
    Tendsto u atTop atTop ∨ ∃ (H : ℝ) (φ : ℕ → ℕ),
      0 ≤ H ∧ StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 H) := by
  by_cases ht : Tendsto u atTop atTop
  · exact Or.inl ht
  right
  have hf : ∃ R : ℝ, ∃ᶠ n in atTop, u n ≤ R := by
    by_contra hn
    apply ht
    apply tendsto_atTop.2
    intro R
    have hnot : ¬ ∃ᶠ n in atTop, u n ≤ R := fun h => hn ⟨R,h⟩
    have he : ∀ᶠ n in atTop, ¬ u n ≤ R := by simpa only [Filter.not_frequently] using hnot
    exact he.mono (fun _ h => (lt_of_not_ge h).le)
  obtain ⟨R,hR⟩ := hf
  have hb : ∃ᶠ n in atTop, u n∈Metric.closedBall (0:ℝ) R := by
    apply hR.mono
    intro n hn
    simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hu n)] using hn
  obtain ⟨H,_,φ,hφ,hH⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hb
  have hnonneg : 0 ≤ H := le_of_tendsto_of_tendsto tendsto_const_nhds hH
    (Eventually.of_forall (fun n => hu (φ n)))
  exact ⟨H,φ,hnonneg,hφ,hH⟩

-- The finite positive limit is in fact at least one.  If K < 1, the target
-- centre is separated from every other root by a distance proportional
-- to m, so the same contraction gives a critical point in the unit disc.
theorem macro_k_ge_one15 (d : ℕ → Counterexample12) (K : ℝ) (hK : 0 < K)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K)) : 1 ≤ K := by
  by_contra! hsmall
  let H : ℝ := 1/K
  let δ : ℝ := (H-1)/4
  let C : ℝ := H+2
  have hH : 1 < H := (lt_div_iff₀ hK).2 (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  have heq (z : Counterexample12) : z.h/(z.m:ℝ)=1/z.k := by
    apply (div_eq_div_iff z.mRpos.ne' z.kpos.ne').2
    simpa only [mul_comm,one_mul,mul_one] using z.k_h
  have hh : Tendsto (fun n => (d n).h/((d n).m:ℝ)) atTop (𝓝 H) := by
    simp_rw [heq]
    exact (tendsto_const_nhds (x := (1:ℝ))).div hk hK.ne'
  have ha : Tendsto (fun n => (d n).a/((d n).m:ℝ)) atTop (𝓝 H) := by
    have h := hh.mul (counterexample_r_limit12 d hm)
    convert h using 1
    · funext n
      rw [(d n).a_eq]
      ring
    · rw [mul_one]
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hEv : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [hmR.eventually (eventually_ge_atTop (2/δ)),
      hmR.eventually (eventually_ge_atTop (2*C/δ)),
      hmR.eventually (eventually_ge_atTop (2*(C+2)/δ^2)),
      hmR.eventually (eventually_ge_atTop 1),
      hh.eventually (eventually_gt_nhds (show 1+2*δ < H by dsimp [δ]; linarith)),
      hh.eventually (eventually_lt_nhds (show H < C by dsimp [C]; linarith)),
      ha.eventually (eventually_lt_nhds (show H < C by dsimp [C]; linarith))] with n h1 h2 h3 h4 h5 h6 h7
    let z := d n
    let M : ℝ := z.m
    have h1' : 2 ≤ δ*M := by
      have h := (div_le_iff₀ hδ).1 h1
      simpa [M,z,mul_comm] using h
    have h2' : 2*C ≤ δ*M := by
      have h := (div_le_iff₀ hδ).1 h2
      simpa [M,z,mul_comm] using h
    have h3' : 2*(C+2) ≤ δ^2*M := by
      have h := (div_le_iff₀ (pow_pos hδ 2)).1 h3
      simpa [M,z,mul_comm] using h
    have h5' : (1+2*δ)*M < z.h := (lt_div_iff₀ z.mRpos).1 h5
    have h7' : z.a < C*M := (div_lt_iff₀ z.mRpos).1 h7
    have hmul := mul_le_mul_of_nonneg_right h3' z.mRpos.le
    apply z.far_criterion15 (δ*M) (mul_pos hδ z.mRpos)
    · change M+1+1+δ*M ≤ z.h
      linarith only [h1',h5']
    · change z.h/M ≤ δ*M/2
      linarith only [h6,h2']
    · change z.a+(M+1) ≤ (δ*M)^2/2
      change 1 ≤ M at h4
      change 2*(C+2)*M ≤ δ^2*M*M at hmul
      nlinarith only [h4,h7',hmul]
  exact hEv.exists.elim (fun _ h => h)

-- Every unbounded-degree counterexample sequence has a macro-scale
-- subsequence. All other scales are excluded by Steps 12--14.
theorem counterexample_macro_subseq15 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) :
    ∃ (K : ℝ) (φ : ℕ → ℕ), 1 ≤ K ∧ StrictMono φ ∧
      Tendsto (fun n => (d (φ n)).h) atTop atTop ∧
      Tendsto (fun n => (d (φ n)).k) atTop (𝓝 K) := by
  rcases nonnegative_subseq15 (fun n => (d n).h) (fun n => (d n).hpos.le) with hh | ⟨H,φ,hH,hφ,hl⟩
  · rcases nonnegative_subseq15 (fun n => (d n).k) (fun n => (d n).kpos.le) with hk | ⟨K,φ,hK,hφ,hl⟩
    · exact (intermediate_scale_exclusion13 d hh hk).elim
    · have hme : ∀ᶠ n in atTop, 4 ≤ (d (φ n)).m := (hm.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 4)
      have hk : (1/32:ℝ) ≤ K := le_of_tendsto_of_tendsto tendsto_const_nhds hl
        (hme.mono (fun n hn => (d (φ n)).k_lower15 hn))
      have hK1 : 1 ≤ K := macro_k_ge_one15 (d ∘ φ) K (by linarith only [hk])
        (hm.comp hφ.tendsto_atTop) hl
      exact ⟨K,φ,hK1,hφ,hh.comp hφ.tendsto_atTop,hl⟩
  · let e := d ∘ φ
    have hm' : Tendsto (fun n => (e n).m) atTop atTop := hm.comp hφ.tendsto_atTop
    have hh' : Tendsto (fun n => (e n).h) atTop (𝓝 H) := hl
    by_cases hz : H=0
    · have ha := counterexample_a_limit12 e H hm' hh'
      rw [hz] at ha
      exact (small_scale_exclusion14 e hm' ha).elim
    · exact (bounded_scale_exclusion12 e H (lt_of_le_of_ne hH (Ne.symm hz)) hm' hh').elim

-- Build the actual Step12 data, rather than postulate a counterexample
-- sequence or treat the Schur weights as unproved axioms.
theorem counterexample_of_failure15 {m : ℕ} (hm : 2 ≤ m) (hb : ¬GCdegree m) :
    ∃ d : Counterexample12, d.m=m := by
  classical
  obtain ⟨a,y,v,ha,hB,hex,hv,hvn,hvs⟩ := (not_gcDegree_iff_balanced_normalized7 hm).mp hb
  obtain ⟨w,hf,⟨S⟩⟩ := malamud_pereira8C (a:ℂ) y
  have hmpos : 0 < m := by omega
  have hx (j : Fin m) : 1 < ‖(realCentre8 m a:ℂ)-w j‖ := by
    rw [realCentre8_cast]
    exact hex _ (critical_of_factorization _ _ _ hf j)
  have ha' : 0 < a := by
    by_contra! hn
    have haz : a=0 := le_antisymm hn ha
    have hc : realCentre8 m a=0 := by rw [haz]; simp [realCentre8]
    have hB' := normalized_critical_budget8 a y w ha hB S
    rw [hc,add_zero] at hB'
    have hp (j : Fin m) : 0 < ‖w j‖-1 := by
      have ht := hx j
      rw [hc,Complex.ofReal_zero,zero_sub,norm_neg] at ht
      linarith
    have hs : 0<∑ j, (‖w j‖-1) := Finset.sum_pos (fun j _ => hp j) ⟨⟨0,hmpos⟩,Finset.mem_univ _⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    linarith
  exact ⟨⟨m,hmpos,a,ha',y,w,v,hB,hf,S,hx,hv,hvn,hvs⟩,rfl⟩

theorem unbounded_sequence15 (hb : UnboundedCounterexamples) :
    ∃ d : ℕ → Counterexample12, Tendsto (fun n => (d n).m) atTop atTop := by
  classical
  have hex (n : ℕ) : ∃ d : Counterexample12, n+2 ≤ d.m := by
    obtain ⟨m,hm,hbad⟩ := hb (n+2)
    obtain ⟨d,hd⟩ := counterexample_of_failure15 (show 2 ≤ m by omega) hbad
    exact ⟨d,by rw [hd]; exact hm⟩
  choose d hd using hex
  refine ⟨d,tendsto_atTop.2 ?_⟩
  intro M
  filter_upwards [eventually_ge_atTop M] with n hn
  exact hn.trans (by have := hd n; omega)

-- The macro-scale statement, proved below by macro_scale_exclusion15.
def MacroScaleExclusion15 : Prop :=
  ∀ (d : ℕ → Counterexample12) (K : ℝ), 1 ≤ K →
    Tendsto (fun n => (d n).m) atTop atTop →
    Tendsto (fun n => (d n).h) atTop atTop →
    Tendsto (fun n => (d n).k) atTop (𝓝 K) → False

-- The logical assembly lemma; its input is proved later in this module.
theorem eventuallyGC_of_macro15 (hmacro : MacroScaleExclusion15) : EventuallyGC := by
  apply eventuallyGC_iff_not_unbounded.mpr
  intro hb
  obtain ⟨d,hm⟩ := unbounded_sequence15 hb
  obtain ⟨K,φ,hK,hφ,hh,hk⟩ := counterexample_macro_subseq15 d hm
  exact hmacro (d ∘ φ) K hK (hm.comp hφ.tendsto_atTop) hh hk

theorem eventuallyBorcea_of_macro15 (hmacro : MacroScaleExclusion15) : EventuallyBorcea :=
  eventuallyGC_implies_eventuallyBorcea (eventuallyGC_of_macro15 hmacro)

-- Algebraic form of the quadratic Schur estimate used at the exceptional
-- macro boundary. Directly prove it for two roots, rather than invoking
-- an additional black-box Schur criterion.
theorem quadratic_schur_inside15 (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖u*v‖ < 1 ∧ ‖(u+v)-u*v*star (u+v)‖ < 1-‖u*v‖^2 := by
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  have hprod : ‖u‖*‖v‖ < 1 := by
    calc
      _ ≤ ‖u‖*1 := mul_le_mul_of_nonneg_left hv.le hu0
      _ < 1 := by simpa using hu
  constructor
  · rwa [norm_mul]
  have hu2 : 0 ≤ 1-‖u‖^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ 1+‖u‖ by positivity)]
  have hv2 : 0 ≤ 1-‖v‖^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv.le) (show 0 ≤ 1+‖v‖ by positivity)]
  have hid : (u+v)-u*v*star (u+v)=u*(1-(‖v‖^2:ℝ):ℂ)+v*(1-(‖u‖^2:ℝ):ℂ) := by
    have hu' : u*star u=(‖u‖^2:ℝ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
    have hv' : v*star v=(‖v‖^2:ℝ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
    rw [star_add]
    rw [← hu',← hv']
    ring
  rw [hid,norm_mul]
  have ht := norm_add_le (u*(1-(‖v‖^2:ℝ):ℂ)) (v*(1-(‖u‖^2:ℝ):ℂ))
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg hu2,Complex.norm_of_nonneg hv2] at ht
  have hpos : 0 < (1-‖u‖)*(1-‖v‖)*(1-‖u‖*‖v‖) :=
    mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)) (sub_pos.mpr hprod)
  have ht' : ‖u*(1-(‖v‖^2:ℝ):ℂ)+v*(1-(‖u‖^2:ℝ):ℂ)‖ ≤ ‖u‖*(1-‖v‖^2)+‖v‖*(1-‖u‖^2) := by
    convert ht using 1 <;> push_cast <;> ring
  exact lt_of_le_of_lt ht' (by nlinarith only [hpos])

-- Reciprocal version of the quadratic Schur test, in precisely the form
-- needed for two local critical roots outside the budget disc.
theorem quadratic_schur_outside15 (p q : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : R < ‖p‖) (hq : R < ‖q‖) :
    R^2 < ‖p*q‖ ∧
    R*‖(p+q)*star (p*q)-((R^2:ℝ):ℂ)*star (p+q)‖ < ‖p*q‖^2-R^4 := by
  let U := p+q
  let V := p*q
  let u : ℂ := (R:ℂ)/p
  let v : ℂ := (R:ℂ)/q
  have hpn : p ≠ 0 := norm_pos_iff.mp (hR.trans hp)
  have hqn : q ≠ 0 := norm_pos_iff.mp (hR.trans hq)
  have hVn : V ≠ 0 := mul_ne_zero hpn hqn
  have hVp : 0 < ‖V‖ := norm_pos_iff.mpr hVn
  have hu : ‖u‖ < 1 := by
    unfold u
    rw [norm_div,Complex.norm_of_nonneg hR.le]
    exact (div_lt_one (hR.trans hp)).2 hp
  have hv : ‖v‖ < 1 := by
    unfold v
    rw [norm_div,Complex.norm_of_nonneg hR.le]
    exact (div_lt_one (hR.trans hq)).2 hq
  obtain ⟨hprod,hs⟩ := quadratic_schur_inside15 u v hu hv
  have huv : u*v=((R^2:ℝ):ℂ)/V := by
    dsimp [u,v,V]
    push_cast
    field_simp [hpn,hqn] <;> ring
  have hus : u+v=(R:ℂ)*U/V := by
    dsimp [u,v,U,V]
    field_simp [hpn,hqn] <;> ring
  change R^2 < ‖V‖ ∧ R*‖U*star V-((R^2:ℝ):ℂ)*star U‖ < ‖V‖^2-R^4
  have hnorm : ‖u*v‖=R^2/‖V‖ := by
    rw [huv,norm_div,Complex.norm_of_nonneg (sq_nonneg R)]
  rw [hnorm] at hprod
  refine ⟨(div_lt_one hVp).1 hprod,?_⟩
  have hstar : star V ≠ 0 := by simpa using hVn
  have hid : (u+v)-u*v*star (u+v) =
      (R:ℂ)/(V*star V)*(U*star V-((R^2:ℝ):ℂ)*star U) := by
    rw [hus,huv]
    have hRstar : star (R:ℂ) = (R:ℂ) := by simp
    simp only [star_div₀,star_mul,hRstar]
    field_simp [hVn,hstar] <;> ring
  rw [hid,norm_mul,norm_div,Complex.norm_of_nonneg hR.le,norm_mul,norm_star,hnorm] at hs
  have h := mul_lt_mul_of_pos_right hs (pow_pos hVp 2)
  have hl : R/(‖V‖*‖V‖)*‖U*star V-((R^2:ℝ):ℂ)*star U‖*‖V‖^2 =
      R*‖U*star V-((R^2:ℝ):ℂ)*star U‖ := by
    field_simp [hVp.ne'] <;> ring
  have hr : (1-(R^2/‖V‖)^2)*‖V‖^2=‖V‖^2-R^4 := by
    field_simp [hVp.ne'] <;> ring
  rw [hl,hr] at h
  exact h

-- The exact cancellation responsible for the m(1-r) lower bound.
theorem quadratic_boundary_identity15 (m : ℝ) (x : ℂ) :
    ((m:ℂ)*(x-1))*star (-x)-((‖x‖^2:ℝ):ℂ)*star ((m:ℂ)*(x-1)) =
      (m:ℂ)*star x*((1-‖x‖^2:ℝ):ℂ) := by
  have hnorm : x*star x=(‖x‖^2:ℝ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
  rw [Complex.ofReal_sub,Complex.ofReal_one,← hnorm]
  have hmstar : star (m:ℂ) = (m:ℂ) := by simp
  simp only [star_neg,star_mul,star_sub,star_one,hmstar]
  ring

-- Entire real/complex algebraic endgame of the exceptional d=2 branch.
-- Inputs U1,V1 are the coefficients of the two actual local critical
-- roots; the O(T/m) estimates still have to be obtained analytically.
theorem quadratic_boundary_exclusion15 (m C L T : ℝ) (x p q : ℂ)
    (hm : 32*(L+2) ≤ m) (hL : 0 ≤ L) (hC : 0 ≤ C) (hCm : 4*C ≤ m)
    (hT : 0 ≤ T) (hr : 3/4 ≤ ‖x‖)
    (hU : ‖(m:ℂ)*(x-1)‖ ≤ L)
    (hUerr : ‖p+q-(m:ℂ)*(x-1)‖ ≤ C*T/m)
    (hVerr : ‖p*q-(-x)‖ ≤ C*T/m)
    (hp : ‖x‖+T < ‖p‖) (hq : ‖x‖+T < ‖q‖) : False := by
  let r := ‖x‖
  let R := r+T
  let U0 : ℂ := (m:ℂ)*(x-1)
  let V0 : ℂ := -x
  let U1 := p+q
  let V1 := p*q
  have hm0 : 0 < m := by linarith only [hm,hL]
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hV0 : ‖V0‖=r := by simp [V0,r]
  have hU0 : ‖U0‖ ≤ L := hU
  have hUe : ‖U1-U0‖ ≤ T/4 := by
    apply hUerr.trans
    apply (div_le_iff₀ hm0).2
    have hh := mul_le_mul_of_nonneg_right hCm hT
    nlinarith only [hh]
  have hVe : ‖V1-V0‖ ≤ T/4 := by
    apply hVerr.trans
    apply (div_le_iff₀ hm0).2
    have hh := mul_le_mul_of_nonneg_right hCm hT
    nlinarith only [hh]
  have hVupper : ‖V1‖ ≤ r+T/4 := by
    have h := norm_add_le (V1-V0) V0
    rw [sub_add_cancel,hV0] at h
    linarith only [h,hVe]
  obtain ⟨hVlower,hSchur⟩ := quadratic_schur_outside15 p q R hR0 hp hq
  change R^2 < ‖V1‖ at hVlower
  change R*‖U1*star V1-((R^2:ℝ):ℂ)*star U1‖ < ‖V1‖^2-R^4 at hSchur
  have hrT : 0 ≤ (2*r-5/4)*T := mul_nonneg (by dsimp [r]; linarith) hT
  have hRT : r^2+T < r := by
    have hh := sq_nonneg T
    dsimp [R] at hVlower
    nlinarith only [hVlower,hVupper,hrT,hh]
  have hr1 : r < 1 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) hr0.le
    nlinarith only [hRT,hh,hT]
  have hT1 : T ≤ 1-r := by
    have hh := sq_nonneg (1-r)
    nlinarith only [hRT,hh]
  have hR1 : R ≤ 1 := by dsimp [R]; linarith only [hT1]
  have hV1 : ‖V1‖ ≤ 1 := by linarith only [hVupper,hT1,hT]
  have hRr : r ≤ R := by dsimp [R]; linarith
  have hR2 : R^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) (show 0 ≤ R+1 by positivity)]
  have hsq : 0 ≤ R^2-r^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hRr) (add_nonneg hR0.le hr0.le)]
  have hsq2 : R^2-r^2 ≤ 2*T := by
    have he : R^2-r^2=T*(R+r) := by dsimp [R]; ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left (show R+r ≤ 2 by linarith only [hR1,hr1]) hT
    nlinarith only [h]
  let E := U1*star V1-((R^2:ℝ):ℂ)*star U1
  let E0 := U0*star V0-((r^2:ℝ):ℂ)*star U0
  have hE0 : ‖E0‖=m*r*(1-r^2) := by
    change ‖((m:ℂ)*(x-1))*star (-x)-((‖x‖^2:ℝ):ℂ)*star ((m:ℂ)*(x-1))‖ = m*‖x‖*(1-‖x‖^2)
    rw [quadratic_boundary_identity15,norm_mul,norm_mul,norm_star,
      Complex.norm_of_nonneg hm0.le,Complex.norm_of_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by positivity)] : 0 ≤ 1-r^2)]
  have hEid : E-E0=(U1-U0)*star V1+U0*star (V1-V0)-
      ((R^2:ℝ):ℂ)*star (U1-U0)-((R^2-r^2:ℝ):ℂ)*star U0 := by
    change (U1*star V1-((R^2:ℝ):ℂ)*star U1)-(U0*star V0-((r^2:ℝ):ℂ)*star U0) = _
    simp only [star_sub]
    push_cast
    ring
  have h1 : ‖(U1-U0)*star V1‖ ≤ T/4 := by
    rw [norm_mul,norm_star]
    calc
      _ ≤ ‖U1-U0‖*1 := mul_le_mul_of_nonneg_left hV1 (norm_nonneg _)
      _ ≤ T/4 := by simpa using hUe
  have h2 : ‖U0*star (V1-V0)‖ ≤ L*(T/4) := by
    rw [norm_mul,norm_star]
    exact mul_le_mul hU0 hVe (norm_nonneg _) hL
  have h3 : ‖((R^2:ℝ):ℂ)*star (U1-U0)‖ ≤ T/4 := by
    rw [norm_mul,norm_star,Complex.norm_of_nonneg (sq_nonneg R)]
    calc
      _ ≤ 1*‖U1-U0‖ := mul_le_mul_of_nonneg_right hR2 (norm_nonneg _)
      _ ≤ T/4 := by simpa using hUe
  have h4 : ‖((R^2-r^2:ℝ):ℂ)*star U0‖ ≤ 2*T*L := by
    rw [norm_mul,norm_star,Complex.norm_of_nonneg hsq]
    exact mul_le_mul hsq2 hU0 (norm_nonneg _) (by positivity)
  have hEupper : ‖E-E0‖ ≤ (2+3*L)*T := by
    rw [hEid]
    have ha := norm_sub_le ((U1-U0)*star V1+U0*star (V1-V0)-((R^2:ℝ):ℂ)*star (U1-U0)) (((R^2-r^2:ℝ):ℂ)*star U0)
    have hb := norm_sub_le ((U1-U0)*star V1+U0*star (V1-V0)) (((R^2:ℝ):ℂ)*star (U1-U0))
    have hc := norm_add_le ((U1-U0)*star V1) (U0*star (V1-V0))
    nlinarith only [ha,hb,hc,h1,h2,h3,h4,hT,mul_nonneg hL hT]
  have hElo : m*r*(1-r^2)-(2+3*L)*T ≤ ‖E‖ := by
    have hh := norm_sub_le E (E-E0)
    rw [show E-(E-E0)=E0 by ring,hE0] at hh
    linarith only [hh,hEupper]
  have hfactor : 1-r ≤ 1-r^2 := by nlinarith only [mul_nonneg hr0.le (sub_nonneg.mpr hr1.le)]
  have hmain : m*(3/4)*(1-r) ≤ m*r*(1-r^2) := by
    have hrr : (3/4:ℝ) ≤ r := hr
    have h := mul_le_mul hrr hfactor (sub_nonneg.mpr hr1.le) hr0.le
    have hh := mul_le_mul_of_nonneg_left h hm0.le
    nlinarith only [hh]
  have hTmul := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 2+3*L by positivity)
  have hM : 2+3*L ≤ m/4 := by linarith only [hm,hL]
  have hMmul := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hr1.le)
  have hlow : m/2*(1-r) ≤ ‖E‖ := by nlinarith only [hElo,hmain,hTmul,hMmul]
  have hRmin : 3/4 ≤ R := le_trans hr hRr
  have hLHS : (3/4)*(m/2*(1-r)) ≤ R*‖E‖ :=
    mul_le_mul hRmin hlow (mul_nonneg (div_nonneg hm0.le (by norm_num)) (sub_nonneg.mpr hr1.le)) hR0.le
  have hV1sq : ‖V1‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hV1) (show 0 ≤ 1+‖V1‖ by positivity)]
  have hR4 : r^4 ≤ R^4 := by
    have hsq' : 0 ≤ R^2+r^2 := by positivity
    nlinarith only [mul_nonneg hsq hsq']
  have hfour : 1-r^4 ≤ 4*(1-r) := by
    have hh : 0 ≤ (1-r)^2*(r^2+2*r+3) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith only [hh]
  have hm64 : 64 ≤ m := by linarith only [hm,hL]
  have hlarge := mul_le_mul_of_nonneg_right hm64 (sub_nonneg.mpr hr1.le)
  change R*‖E‖ < ‖V1‖^2-R^4 at hSchur
  nlinarith only [hLHS,hV1sq,hR4,hfour,hlarge,hSchur,hr1]

/-! Beginning of the permanent branch. The following lemma compresses an
arbitrary finite linear form to a single coordinate without increasing its
l1 budget (cf. Barvinok, arXiv:1801.04191, Lemma 2.1). The choice of a
maximal coefficient gives a shorter proof than the compactness argument. -/
theorem sparsify_linear_form15 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c a : ι → ℂ) :
    ∃ b : ι → ℂ,
      (∀ i, i∉s → b i=0) ∧
      (∀ i j, b i ≠ 0 → b j ≠ 0 → i=j) ∧
      (∑ i∈s, c i*b i)=(∑ i∈s, c i*a i) ∧
      (∑ i∈s, ‖b i‖) ≤ ∑ i∈s, ‖a i‖ := by
  classical
  by_cases hz : ∀ i∈s, c i=0
  · refine ⟨fun _ => 0,by simp,by simp,?_,?_⟩
    · simp only [mul_zero,Finset.sum_const_zero]
      symm
      exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi,zero_mul])
    · simp only [norm_zero,Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
  · push_neg at hz
    obtain ⟨i,hi,hci⟩ := hz
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => ‖c i‖) ⟨i,hi⟩
    have hjpos : 0 < ‖c j‖ := (norm_pos_iff.mpr hci).trans_le (hmax i hi)
    have hjne : c j ≠ 0 := norm_pos_iff.mp hjpos
    let Z := ∑ i∈s, c i*a i
    let b : ι → ℂ := fun i => if i=j then Z/c j else 0
    have hbj : b j=Z/c j := by simp [b]
    have hb0 (i : ι) (hi : i ≠ j) : b i=0 := by simp [b,hi]
    refine ⟨b,?_,?_,?_,?_⟩
    · intro i hi
      exact hb0 i (by intro he; subst i; exact hi hj)
    · intro i k hi hk
      have hi' : i=j := by by_contra hn; exact hi (hb0 i hn)
      have hk' : k=j := by by_contra hn; exact hk (hb0 k hn)
      exact hi'.trans hk'.symm
    · rw [Finset.sum_eq_single j (fun i hi hij => by rw [hb0 i hij,mul_zero]) (fun hn => (hn hj).elim),hbj]
      change c j*(Z/c j)=Z
      field_simp [hjne] <;> ring
    · rw [Finset.sum_eq_single j (fun i hi hij => by rw [hb0 i hij,norm_zero]) (fun hn => (hn hj).elim),hbj,norm_div]
      apply (div_le_iff₀ hjpos).2
      calc
        ‖Z‖ ≤ ∑ i∈s, ‖c i*a i‖ := norm_sum_le _ _
        _ ≤ ∑ i∈s, ‖a i‖*‖c j‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul,mul_comm ‖c i‖]
          exact mul_le_mul_of_nonneg_left (hmax i hi) (norm_nonneg _)
        _=_ := by rw [Finset.sum_mul]

-- A custom permanent avoids relying on a matrix-permanent API in the
-- pinned Mathlib version. Its argument is an ordinary square array.
def permanent15 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i)

def permRowCoeff15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (i j : ι) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ i=j),
    ∏ k ∈ Finset.univ.erase i, A k (σ k)

theorem permanent_row_expansion15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (i : ι) : permanent15 A = ∑ j, A i j*permRowCoeff15 A i j := by
  classical
  unfold permanent15 permRowCoeff15
  calc
    _ = ∑ σ : Equiv.Perm ι, A i (σ i)*(∏ k ∈ Finset.univ.erase i,A k (σ k)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [mul_comm]
      exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = ∑ σ : Equiv.Perm ι, ∑ j : ι,
        if σ i=j then A i j*(∏ k ∈ Finset.univ.erase i,A k (σ k)) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      symm
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ = ∑ j : ι, ∑ σ : Equiv.Perm ι,
        if σ i=j then A i j*(∏ k ∈ Finset.univ.erase i,A k (σ k)) else 0 := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.sum_filter]

-- Concentrate the off-diagonal entries of one row while preserving the
-- permanent and every other row, including all diagonal entries.
theorem permanent_concentrate_row15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (i : ι) :
    ∃ B : ι → ι → ℂ,
      permanent15 B=permanent15 A ∧
      (∀ k, k ≠ i → B k=A k) ∧ B i i=A i i ∧
      (∀ j k, j ≠ i → k ≠ i → B i j ≠ 0 → B i k ≠ 0 → j=k) ∧
      (∑ j ∈ Finset.univ.erase i, ‖B i j‖) ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  classical
  let s : Finset ι := Finset.univ.erase i
  obtain ⟨b,hb0,hbs,heq,hbudget⟩ := sparsify_linear_form15 s (permRowCoeff15 A i) (A i)
  let B : ι → ι → ℂ := fun k j => if k=i then (if j=i then A i i else b j) else A k j
  have hrow (k : ι) (hk : k ≠ i) : B k=A k := by funext j; simp [B,hk]
  have hdiag : B i i=A i i := by simp [B]
  have hentry (j : ι) (hj : j ≠ i) : B i j=b j := by simp [B,hj]
  have hco (j : ι) : permRowCoeff15 B i j=permRowCoeff15 A i j := by
    unfold permRowCoeff15
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.prod_congr rfl
    intro k hk
    rw [hrow k (Finset.mem_erase.mp hk).1]
  refine ⟨B,?_,hrow,hdiag,?_,?_⟩
  · rw [permanent_row_expansion15 B i,permanent_row_expansion15 A i]
    simp_rw [hco]
    have hB : (∑ j, B i j*permRowCoeff15 A i j) =
        (∑ j∈s, B i j*permRowCoeff15 A i j)+B i i*permRowCoeff15 A i i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hA : (∑ j, A i j*permRowCoeff15 A i j) =
        (∑ j∈s, A i j*permRowCoeff15 A i j)+A i i*permRowCoeff15 A i i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    rw [hB,hA,hdiag]
    congr 1
    calc
      _ = ∑ j∈s, permRowCoeff15 A i j*b j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hentry j (Finset.mem_erase.mp hj).1,mul_comm]
      _ = ∑ j∈s, permRowCoeff15 A i j*A i j := heq
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        ring
  · intro j k hj hk h1 h2
    rw [hentry j hj] at h1
    rw [hentry k hk] at h2
    exact hbs j k h1 h2
  · calc
      _ = ∑ j∈s, ‖b j‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hentry j (Finset.mem_erase.mp hj).1]
      _ ≤ _ := hbudget


-- Iterate the single-row operation over a finite set of rows.
theorem permanent_sparsify15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) :
    ∃ B : ι → ι → ℂ,
      permanent15 B=permanent15 A ∧
      (∀ i, B i i=A i i) ∧
      (∀ i, (∑ j ∈ Finset.univ.erase i, ‖B i j‖) ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖) ∧
      (∀ i j k, j ≠ i → k ≠ i → B i j ≠ 0 → B i k ≠ 0 → j=k) := by
  classical
  have aux (s : Finset ι) : ∃ B : ι → ι → ℂ,
      permanent15 B=permanent15 A ∧
      (∀ i, B i i=A i i) ∧
      (∀ i, (∑ j ∈ Finset.univ.erase i, ‖B i j‖) ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖) ∧
      (∀ i∈s, ∀ j k, j ≠ i → k ≠ i → B i j ≠ 0 → B i k ≠ 0 → j=k) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A,rfl,fun _ => rfl,fun _ => le_rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨B,hB,hBd,hBb,hBs⟩ := ih
      obtain ⟨D,hD,hrow,hDd,hDs,hDb⟩ := permanent_concentrate_row15 B i
      refine ⟨D,hD.trans hB,?_,?_,?_⟩
      · intro k
        by_cases hk : k=i
        · subst k
          exact hDd.trans (hBd i)
        · rw [hrow k hk,hBd]
      · intro k
        by_cases hk : k=i
        · subst k
          exact hDb.trans (hBb i)
        · rw [hrow k hk]
          exact hBb k
      · intro k hk j l hj hl h1 h2
        rcases Finset.mem_insert.mp hk with he | hs
        · subst k
          exact hDs j l hj hl h1 h2
        · have hki : k ≠ i := by intro he; subst k; exact hi hs
          rw [hrow k hki] at h1 h2
          exact hBs k hs j l hj hl h1 h2
  obtain ⟨B,hB,hBd,hBb,hBs⟩ := aux Finset.univ
  exact ⟨B,hB,hBd,hBb,fun i => hBs i (Finset.mem_univ i)⟩

-- The local limit polynomial in degrees one and two, in factorized form.
theorem local_linear15 : (X-1:Polynomial ℂ)+(X-1:Polynomial ℂ).derivative=X := by
  simp [Polynomial.derivative_sub] <;> ring

theorem local_quadratic15 (b : ℂ) :
    ((X-1)*(X-C b):Polynomial ℂ)+((X-1)*(X-C b):Polynomial ℂ).derivative =
      X^2+C (1-b)*X-1 := by
  simp only [Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_X,
    Polynomial.derivative_one,Polynomial.derivative_C,sub_zero,one_mul,mul_one]
  rw [map_sub,map_one]
  ring

theorem local_quadratic_product15 (b p q : ℂ)
    (hf : ((X-1)*(X-C b):Polynomial ℂ)+((X-1)*(X-C b):Polynomial ℂ).derivative =
      (X-C p)*(X-C q)) : p*q= -1 := by
  rw [local_quadratic15] at hf
  have he := congrArg (Polynomial.eval 0) hf
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one] at he
  linear_combination -he

theorem local_quadratic_bound15 (b p q : ℂ)
    (hf : ((X-1)*(X-C b):Polynomial ℂ)+((X-1)*(X-C b):Polynomial ℂ).derivative =
      (X-C p)*(X-C q)) : ‖p‖ ≤ 1 ∨ ‖q‖ ≤ 1 := by
  have h := congrArg norm (local_quadratic_product15 b p q hf)
  rw [norm_mul,norm_neg,norm_one] at h
  by_contra! hn
  have hh : (1:ℝ)*1 < ‖p‖*‖q‖ := calc
    _ < ‖p‖*1 := mul_lt_mul_of_pos_right hn.1 (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.2.le (norm_nonneg _)
  linarith


/-! Sparse graph argument for strict diagonal dominance. We work with the
support of permutations rather than with a graph library. -/

def moved15 {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) : Finset ι :=
  Finset.univ.filter (fun i => σ i ≠ i)

def permWeight15 {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) (σ : Equiv.Perm ι) : ℂ :=
  ∏ i, A i (σ i)

@[simp] theorem mem_moved15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i : ι) : i ∈ moved15 σ ↔ σ i ≠ i := by
  simp [moved15]

theorem moved_image15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i : ι) : σ i ∈ moved15 σ ↔ i ∈ moved15 σ := by
  simp only [mem_moved15]
  exact not_congr σ.injective.eq_iff

theorem moved_empty15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (h : moved15 σ = ∅) : σ = 1 := by
  ext i
  change σ i = i
  by_contra hn
  have hi := (mem_moved15 σ i).2 hn
  rw [h] at hi
  simp at hi

theorem permWeight_ne15 {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) (σ : Equiv.Perm ι) :
    permWeight15 A σ ≠ 0 ↔ ∀ i, A i (σ i) ≠ 0 := by
  classical
  simp [permWeight15, Finset.prod_ne_zero_iff]

-- If two supported permutations move the same vertex, their successors
-- agree. The intersection of their moved sets therefore supports another
-- permutation, obtained by following σ on the intersection and fixing the rest.
theorem sparse_intersection15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i, A i i = 1)
    (hs : ∀ i j k, j ≠ i → k ≠ i → A i j ≠ 0 → A i k ≠ 0 → j = k)
    (σ τ : Equiv.Perm ι) (hσ : permWeight15 A σ ≠ 0) (hτ : permWeight15 A τ ≠ 0) :
    ∃ ρ : Equiv.Perm ι, permWeight15 A ρ ≠ 0 ∧ moved15 ρ = moved15 σ ∩ moved15 τ := by
  classical
  let s := moved15 σ ∩ moved15 τ
  have hs_eq (i : ι) (hi : i ∈ s) : σ i = τ i := by
    have hh := Finset.mem_inter.mp hi
    exact hs i (σ i) (τ i) ((mem_moved15 _ _).1 hh.1) ((mem_moved15 _ _).1 hh.2)
      ((permWeight_ne15 _ _).1 hσ i) ((permWeight_ne15 _ _).1 hτ i)
  have hs_map (i : ι) (hi : i ∈ s) : σ i ∈ s := by
    have hh := Finset.mem_inter.mp hi
    apply Finset.mem_inter.mpr
    exact ⟨(moved_image15 σ i).2 hh.1, by rw [hs_eq i hi]; exact (moved_image15 τ i).2 hh.2⟩
  let f : ι → ι := fun i => if i ∈ s then σ i else i
  have hf : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact σ.injective (by simpa [f,hi,hj] using hij)
    · have he : σ i = j := by simpa [f,hi,hj] using hij
      exact (hj (he ▸ hs_map i hi)).elim
    · have he : i = σ j := by simpa [f,hi,hj] using hij
      exact (hi (he.symm ▸ hs_map j hj)).elim
    · simpa [f,hi,hj] using hij
  let ρ : Equiv.Perm ι := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have hρ (i : ι) : ρ i = f i := rfl
  refine ⟨ρ, (permWeight_ne15 _ _).2 ?_, ?_⟩
  · intro i
    rw [hρ]
    by_cases hi : i ∈ s
    · simpa [f,hi] using (permWeight_ne15 _ _).1 hσ i
    · simp [f,hi,hd]
  · ext i
    change i ∈ moved15 ρ ↔ i ∈ s
    rw [mem_moved15,hρ]
    by_cases hi : i ∈ s
    · simp [f,hi,(mem_moved15 σ i).1 (Finset.mem_inter.mp hi).1]
    · simp [f,hi]

-- A permutation with a minimal nonempty moved set is an entire cycle in
-- the sparse graph. Every other supported permutation either contains
-- that entire moved set or is disjoint from it.
theorem sparse_minimal_dichotomy15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i, A i i = 1)
    (hs : ∀ i j k, j ≠ i → k ≠ i → A i j ≠ 0 → A i k ≠ 0 → j = k)
    (σ τ : Equiv.Perm ι) (hσ : permWeight15 A σ ≠ 0) (hτ : permWeight15 A τ ≠ 0)
    (hmin : ∀ ρ : Equiv.Perm ι, permWeight15 A ρ ≠ 0 → (moved15 ρ).Nonempty →
      (moved15 σ).card ≤ (moved15 ρ).card) :
    Disjoint (moved15 σ) (moved15 τ) ∨ moved15 σ ⊆ moved15 τ := by
  classical
  by_cases hdj : Disjoint (moved15 σ) (moved15 τ)
  · exact Or.inl hdj
  · right
    obtain ⟨ρ,hρ,he⟩ := sparse_intersection15 A hd hs σ τ hσ hτ
    have hn : (moved15 ρ).Nonempty := by
      rw [he]
      by_contra! hz
      apply hdj
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hz
    have hsub : moved15 ρ ⊆ moved15 σ := by rw [he]; exact Finset.inter_subset_left
    have hcard := hmin ρ hρ hn
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← heq,he]
    exact Finset.inter_subset_right

-- Multiplication by σ gives a bijection between supported permutations
-- fixing its moved set and those agreeing with σ there.
theorem sparse_cycle_bijection15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i, A i i = 1)
    (hs : ∀ i j k, j ≠ i → k ≠ i → A i j ≠ 0 → A i k ≠ 0 → j = k)
    (σ : Equiv.Perm ι) (hσ : permWeight15 A σ ≠ 0) :
    let D := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧
      Disjoint (moved15 σ) (moved15 τ))
    let M := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧
      moved15 σ ⊆ moved15 τ)
    (∑ τ ∈ M, permWeight15 A τ) = permWeight15 A σ * (∑ τ ∈ D, permWeight15 A τ) := by
  classical
  dsimp only
  let D := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧ Disjoint (moved15 σ) (moved15 τ))
  let M := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧ moved15 σ ⊆ moved15 τ)
  change (∑ τ ∈ M, permWeight15 A τ) = permWeight15 A σ * (∑ τ ∈ D, permWeight15 A τ)
  have hD (τ : Equiv.Perm ι) : τ ∈ D ↔ permWeight15 A τ ≠ 0 ∧ Disjoint (moved15 σ) (moved15 τ) := by simp [D]
  have hM (τ : Equiv.Perm ι) : τ ∈ M ↔ permWeight15 A τ ≠ 0 ∧ moved15 σ ⊆ moved15 τ := by simp [M]
  have hfix (τ : Equiv.Perm ι) (ht : τ ∈ D) (i : ι) (hi : i ∈ moved15 σ) : τ i = i := by
    by_contra hn
    exact Finset.disjoint_left.mp ((hD τ).1 ht).2 hi ((mem_moved15 _ _).2 hn)
  have hcomp (τ : Equiv.Perm ι) (ht : τ ∈ D) (i : ι) :
      (σ * τ) i = if i ∈ moved15 σ then σ i else τ i := by
    change σ (τ i) = _
    by_cases hi : i ∈ moved15 σ
    · simp [hi,hfix τ ht i hi]
    · have hni : τ i ∉ moved15 σ := by
        intro hj
        have he := hfix τ ht (τ i) hj
        have he' : τ i = i := τ.injective he
        exact hi (he' ▸ hj)
      have he : σ (τ i) = τ i := by simpa only [mem_moved15,not_not] using hni
      simp [hi,he]
  have hprod (τ : Equiv.Perm ι) (ht : τ ∈ D) :
      permWeight15 A (σ * τ) = permWeight15 A σ * permWeight15 A τ := by
    unfold permWeight15
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hcomp τ ht i]
    by_cases hi : i ∈ moved15 σ
    · rw [if_pos hi,hfix τ ht i hi,hd,mul_one]
    · have he : σ i = i := by simpa only [mem_moved15,not_not] using hi
      rw [if_neg hi,he,hd,one_mul]
  have hmap (τ : Equiv.Perm ι) (ht : τ ∈ D) : σ*τ ∈ M := by
    apply (hM _).2
    refine ⟨?_,?_⟩
    · rw [hprod τ ht]
      exact mul_ne_zero hσ ((hD τ).1 ht).1
    · intro i hi
      rw [mem_moved15,hcomp τ ht i,if_pos hi]
      exact (mem_moved15 _ _).1 hi
  have honto (ρ : Equiv.Perm ι) (hr : ρ ∈ M) : ∃ τ ∈ D, σ*τ = ρ := by
    let τ := σ⁻¹*ρ
    have hagree (i : ι) (hi : i ∈ moved15 σ) : σ i = ρ i :=
      hs i (σ i) (ρ i) ((mem_moved15 _ _).1 hi)
        ((mem_moved15 _ _).1 (((hM ρ).1 hr).2 hi))
        ((permWeight_ne15 _ _).1 hσ i) ((permWeight_ne15 _ _).1 ((hM ρ).1 hr).1 i)
    have hτi (i : ι) : τ i = if i ∈ moved15 σ then i else ρ i := by
      change σ.symm (ρ i) = _
      by_cases hi : i ∈ moved15 σ
      · rw [if_pos hi,← hagree i hi,Equiv.symm_apply_apply]
      · rw [if_neg hi]
        have hni : ρ i ∉ moved15 σ := by
          intro hj
          have hj' : σ.symm (ρ i) ∈ moved15 σ :=
            (moved_image15 σ (σ.symm (ρ i))).1 (by simpa using hj)
          have he := hagree (σ.symm (ρ i)) hj'
          rw [Equiv.apply_symm_apply] at he
          have he' : i = σ.symm (ρ i) := ρ.injective he
          exact hi (he'.symm ▸ hj')
        have he : σ (ρ i) = ρ i := by simpa only [mem_moved15,not_not] using hni
        exact σ.injective (by rw [Equiv.apply_symm_apply,he])
    refine ⟨τ,(hD τ).2 ⟨(permWeight_ne15 _ _).2 ?_,?_⟩,?_⟩
    · intro i
      rw [hτi]
      by_cases hi : i ∈ moved15 σ
      · simp [hi,hd]
      · simpa [hi] using (permWeight_ne15 _ _).1 ((hM ρ).1 hr).1 i
    · rw [Finset.disjoint_left]
      intro i hi hj
      exact ((mem_moved15 _ _).1 hj) (by rw [hτi,if_pos hi])
    · dsimp [τ]
      group
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun τ _ => σ*τ)
  · exact hmap
  · intro a ha b hb he
    exact mul_left_cancel he
  · intro b hb
    obtain ⟨a,ha,he⟩ := honto b hb
    exact ⟨a,ha,he⟩
  · intro τ ht
    exact (hprod τ ht).symm

-- Delete a minimal cycle. The permanent factors as (1+cycle weight)
-- times the permanent with all rows of that cycle replaced by identity rows.
theorem sparse_cycle_factor15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i, A i i = 1)
    (hs : ∀ i j k, j ≠ i → k ≠ i → A i j ≠ 0 → A i k ≠ 0 → j = k)
    (σ : Equiv.Perm ι) (hσ : permWeight15 A σ ≠ 0) (hn : (moved15 σ).Nonempty)
    (hmin : ∀ ρ : Equiv.Perm ι, permWeight15 A ρ ≠ 0 → (moved15 ρ).Nonempty →
      (moved15 σ).card ≤ (moved15 ρ).card) :
    permanent15 A = (1+permWeight15 A σ)*permanent15
      (fun i j => if i ∈ moved15 σ ∧ j ≠ i then 0 else A i j) := by
  classical
  let D := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧ Disjoint (moved15 σ) (moved15 τ))
  let M := Finset.univ.filter (fun τ : Equiv.Perm ι => permWeight15 A τ ≠ 0 ∧ moved15 σ ⊆ moved15 τ)
  let B : ι → ι → ℂ := fun i j => if i ∈ moved15 σ ∧ j ≠ i then 0 else A i j
  have hD (τ : Equiv.Perm ι) : τ ∈ D ↔ permWeight15 A τ ≠ 0 ∧ Disjoint (moved15 σ) (moved15 τ) := by simp [D]
  have hM (τ : Equiv.Perm ι) : τ ∈ M ↔ permWeight15 A τ ≠ 0 ∧ moved15 σ ⊆ moved15 τ := by simp [M]
  have hdis : Disjoint D M := by
    rw [Finset.disjoint_left]
    intro τ ht hu
    obtain ⟨i,hi⟩ := hn
    exact Finset.disjoint_left.mp ((hD τ).1 ht).2 hi (((hM τ).1 hu).2 hi)
  have hfull : permanent15 A = (∑ τ ∈ D,permWeight15 A τ)+(∑ τ ∈ M,permWeight15 A τ) := by
    rw [← Finset.sum_union hdis]
    unfold permanent15
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro τ _ ht
    by_contra hτ
    rcases sparse_minimal_dichotomy15 A hd hs σ τ hσ hτ hmin with hh | hh
    · exact ht (Finset.mem_union.mpr (Or.inl ((hD τ).2 ⟨hτ,hh⟩)))
    · exact ht (Finset.mem_union.mpr (Or.inr ((hM τ).2 ⟨hτ,hh⟩)))
  have hdel : permanent15 B = ∑ τ ∈ D,permWeight15 A τ := by
    unfold permanent15
    change (∑ τ : Equiv.Perm ι, permWeight15 B τ) = _
    calc
      _ = ∑ τ ∈ D,permWeight15 B τ := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro τ _ ht
        by_contra hτ
        have hb := (permWeight_ne15 _ _).1 hτ
        apply ht
        apply (hD τ).2
        refine ⟨(permWeight_ne15 _ _).2 ?_,?_⟩
        · intro i
          by_contra hz
          exact hb i (by simp [B,hz])
        · rw [Finset.disjoint_left]
          intro i hi hj
          have hh : i ∈ moved15 σ ∧ τ i ≠ i := ⟨hi,(mem_moved15 _ _).1 hj⟩
          exact hb i (by simp only [B,if_pos hh])
      _ = _ := by
        apply Finset.sum_congr rfl
        intro τ ht
        unfold permWeight15
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ moved15 σ
        · have he : τ i = i := by
            by_contra hn'
            exact Finset.disjoint_left.mp ((hD τ).1 ht).2 hi ((mem_moved15 _ _).2 hn')
          simp [B,he]
        · have hh : ¬(i ∈ moved15 σ ∧ τ i ≠ i) := fun h => hi h.1
          simp only [B,if_neg hh]
  have hb := sparse_cycle_bijection15 A hd hs σ hσ
  change (∑ τ ∈ M,permWeight15 A τ) = permWeight15 A σ*(∑ τ ∈ D,permWeight15 A τ) at hb
  change permanent15 A = _*permanent15 B
  rw [hfull,hb,hdel]
  ring

-- Strict norm bound on a nonidentity supported permutation.
theorem sparse_perm_weight_lt15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hb : ∀ i j, j ≠ i → ‖A i j‖ < 1) (σ : Equiv.Perm ι) (hn : (moved15 σ).Nonempty) :
    ‖permWeight15 A σ‖ < 1 := by
  classical
  obtain ⟨i,hi⟩ := hn
  have hh (j : ι) : ‖A j (σ j)‖ ≤ 1 := by
    by_cases he : σ j=j
    · simp [he,hd]
    · exact (hb j _ he).le
  have hj := hb i (σ i) ((mem_moved15 _ _).1 hi)
  unfold permWeight15
  rw [norm_prod,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hp : (∏ j ∈ Finset.univ.erase i,‖A j (σ j)‖) ≤ 1 := by
    calc
      _ ≤ ∏ j ∈ Finset.univ.erase i,(1:ℝ) := Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hh j)
      _ = 1 := by simp
  calc
    _ ≤ 1*‖A i (σ i)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ < 1 := by simpa using hj

-- Induct over the number of rows which may have off-diagonal entries.
theorem permanent_sparse_nonzero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hs : ∀ i j k, j ≠ i → k ≠ i → A i j ≠ 0 → A i k ≠ 0 → j=k)
    (hb : ∀ i j,j ≠ i → ‖A i j‖ < 1) : permanent15 A ≠ 0 := by
  classical
  have aux (n : ℕ) : ∀ (s : Finset ι) (B : ι → ι → ℂ), s.card = n →
      (∀ i,B i i=1) → (∀ i j k,j ≠ i → k ≠ i → B i j ≠ 0 → B i k ≠ 0 → j=k) →
      (∀ i j,j ≠ i → ‖B i j‖ < 1) → (∀ i∉s, ∀ j,j ≠ i → B i j=0) → permanent15 B ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s B hcard hBd hBs hBb hB0
      let F := Finset.univ.filter (fun σ : Equiv.Perm ι => permWeight15 B σ ≠ 0 ∧ (moved15 σ).Nonempty)
      by_cases hF : F.Nonempty
      · obtain ⟨σ,hσ,hmin⟩ := Finset.exists_min_image F (fun τ => (moved15 τ).card) hF
        have hσ' : permWeight15 B σ ≠ 0 ∧ (moved15 σ).Nonempty := by simpa [F] using hσ
        have hmin' (τ : Equiv.Perm ι) (ht : permWeight15 B τ ≠ 0) (hn : (moved15 τ).Nonempty) :
            (moved15 σ).card ≤ (moved15 τ).card := hmin τ (by simp [F,ht,hn])
        let C := moved15 σ
        let D : ι → ι → ℂ := fun i j => if i∈C ∧ j ≠ i then 0 else B i j
        have hCsub : C ⊆ s := by
          intro i hi
          by_contra hn
          exact (permWeight_ne15 _ _).1 hσ'.1 i (hB0 i hn _ ((mem_moved15 _ _).1 hi))
        have hsub : s\C ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
          intro he
          obtain ⟨i,hi⟩ := hσ'.2
          have his : i∈s\C := by rw [he]; exact hCsub hi
          exact (Finset.mem_sdiff.mp his).2 hi
        have hlt : (s\C).card < n := hcard ▸ Finset.card_lt_card hsub
        have hDne := ih (s\C).card hlt (s\C) D rfl (by intro i; simp [D,hBd])
          (by
            intro i j k hj hk h1 h2
            by_cases hi : i∈C
            · simp [D,hi,hj] at h1
            · exact hBs i j k hj hk (by simpa [D,hi] using h1) (by simpa [D,hi] using h2))
          (by
            intro i j hj
            by_cases hi : i∈C
            · simp [D,hi,hj]
            · simpa [D,hi] using hBb i j hj)
          (by
            intro i hi j hj
            by_cases hc : i∈C
            · simp [D,hc,hj]
            · have hn : i∉s := by intro h; exact hi (Finset.mem_sdiff.mpr ⟨h,hc⟩)
              simp [D,hc,hB0 i hn j hj])
        have he := sparse_cycle_factor15 B hBd hBs σ hσ'.1 hσ'.2 hmin'
        change permanent15 B = (1+permWeight15 B σ)*permanent15 D at he
        rw [he]
        apply mul_ne_zero _ hDne
        intro hz
        have hh : permWeight15 B σ = -1 := by linear_combination hz
        have ht := sparse_perm_weight_lt15 B hBd hBb σ hσ'.2
        rw [hh,norm_neg,norm_one] at ht
        exact (lt_irrefl _ ht)
      · have hzero (τ : Equiv.Perm ι) (ht : τ ≠ 1) : permWeight15 B τ=0 := by
          by_contra hn
          have hm : (moved15 τ).Nonempty := by
            by_contra! he
            exact ht (moved_empty15 τ (Finset.not_nonempty_iff_eq_empty.mp he))
          exact hF ⟨τ,by simp [F,hn,hm]⟩
        have he : permanent15 B=1 := by
          unfold permanent15
          change (∑ τ : Equiv.Perm ι,permWeight15 B τ)=1
          rw [Finset.sum_eq_single (1:Equiv.Perm ι)]
          · simp [permWeight15,hBd]
          · intro τ _ ht; exact hzero τ ht
          · simp
        rw [he]
        exact one_ne_zero
  exact aux (Fintype.card ι) Finset.univ A (by simp) hd hs hb (by simp)

-- Barvinok's strict row bound, here with a finite, explicit proof via
-- sparsification. No external nonvanishing theorem is used as an axiom.
theorem permanent_strict_nonzero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hb : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < 1) : permanent15 A ≠ 0 := by
  classical
  obtain ⟨B,hB,hBd,hBb,hBs⟩ := permanent_sparsify15 A
  rw [← hB]
  apply permanent_sparse_nonzero15 B (fun i => (hBd i).trans (hd i)) hBs
  intro i j hj
  have he := Finset.single_le_sum (f := fun j => ‖B i j‖) (fun j _ => norm_nonneg _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  exact (he.trans (hBb i)).trans_lt (hb i)

-- Diagonal similarity preserves the permanent, since a permutation only
-- rearranges the factors in the numerator of the scaling product.
theorem permanent_similarity15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (v : ι → ℝ) (hv : ∀ i,0 < v i) :
    permanent15 (fun i j => A i j * ((v j:ℂ)/(v i:ℂ))) = permanent15 A := by
  classical
  unfold permanent15
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib]
  have he : (∏ i,(v (σ i):ℂ)) = ∏ i,(v i:ℂ) := by
    exact Equiv.prod_comp σ (fun i => (v i:ℂ))
  rw [he,div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (hv i).ne')),mul_one]

theorem permanent_weighted_nonzero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1) (v : ι → ℝ) (hv : ∀ i,0 < v i)
    (hb : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖*v j) < v i) : permanent15 A ≠ 0 := by
  rw [← permanent_similarity15 A v hv]
  apply permanent_strict_nonzero15
  · intro i
    simp [hd,Complex.ofReal_ne_zero.mpr (hv i).ne']
  · intro i
    have hn (j : ι) : ‖(v j:ℂ)‖=v j := Complex.norm_of_nonneg (hv j).le
    simp only [norm_mul,norm_div,hn]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    exact (div_lt_one (hv i)).2 (hb i)

-- A path to a distinguished deficient row, using only off-diagonal entries.
inductive ReachesPivot15 {ι : Type*} (A : ι → ι → ℂ) (p : ι) : ι → Prop
  | here : ReachesPivot15 A p p
  | step (i j : ι) : i ≠ j → A i j ≠ 0 → ReachesPivot15 A p j → ReachesPivot15 A p i

-- Reachability of the pivot does not depend on the entries in the pivot row.
theorem reaches_replace_pivot15 {ι : Type*} (A B : ι → ι → ℂ) (p : ι)
    (hrow : ∀ i, i ≠ p → B i=A i) (i : ι) (h : ReachesPivot15 A p i) : ReachesPivot15 B p i := by
  induction h with
  | here => exact ReachesPivot15.here
  | step i j hij he _ ih =>
    by_cases hp : i=p
    · subst i
      exact ReachesPivot15.here
    · exact ReachesPivot15.step i j hij (by rw [hrow i hp]; exact he) ih

-- Finite substochastic iteration. u(n,i) is the mass remaining after n
-- steps. Every vertex reaching a deficient row loses some mass in finitely
-- many steps, so a finite sum of iterates gives a strict scaling vector.
def substochIter15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => ∑ j ∈ Finset.univ.erase i, ‖A i j‖*substochIter15 A n j

theorem substoch_nonneg15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (n : ℕ) (i : ι) : 0 ≤ substochIter15 A n i := by
  induction n generalizing i with
  | zero => norm_num [substochIter15]
  | succ n ih =>
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (ih j))

theorem substoch_step_le15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (n : ℕ) (i : ι) : substochIter15 A (n+1) i ≤ substochIter15 A n i := by
  induction n generalizing i with
  | zero => simpa [substochIter15] using hb i
  | succ n ih =>
    change (∑ j ∈ Finset.univ.erase i,‖A i j‖*substochIter15 A (n+1) j) ≤ ∑ j ∈ Finset.univ.erase i,‖A i j‖*substochIter15 A n j
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _))

theorem substoch_antitone15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1) (i : ι) :
    Antitone (fun n => substochIter15 A n i) :=
  antitone_nat_of_succ_le (fun n => substoch_step_le15 A hb n i)

theorem substoch_le_one15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (n : ℕ) (i : ι) : substochIter15 A n i ≤ 1 :=
  substoch_antitone15 A hb i (Nat.zero_le n)

theorem substoch_deficit15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (p : ι) (hp : (∑ j ∈ Finset.univ.erase p,‖A p j‖) < 1)
    (i : ι) (hr : ReachesPivot15 A p i) : ∃ n : ℕ, substochIter15 A n i < 1 := by
  classical
  induction hr with
  | here => exact ⟨1,by simpa [substochIter15] using hp⟩
  | step i j hij he _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    change (∑ k ∈ Finset.univ.erase i,‖A i k‖*substochIter15 A n k) < 1
    apply lt_of_lt_of_le _ (hb i)
    apply Finset.sum_lt_sum
    · intro k _
      have hh := mul_le_mul_of_nonneg_left (substoch_le_one15 A hb n k) (norm_nonneg (A i k))
      simpa using hh
    · exact ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩,by
        have hh := mul_lt_mul_of_pos_left hn (norm_pos_iff.mpr he)
        simpa using hh⟩

theorem permanent_reachable_nonzero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (p : ι) (hp : (∑ j ∈ Finset.univ.erase p,‖A p j‖) < 1)
    (hr : ∀ i, ReachesPivot15 A p i) : permanent15 A ≠ 0 := by
  classical
  choose n hn using fun i => substoch_deficit15 A hb p hp i (hr i)
  let N := 1+∑ i,n i
  have hN : 0 < N := by positivity
  have hNt (i : ι) : substochIter15 A N i < 1 := by
    have hh : n i ≤ ∑ j,n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (substoch_antitone15 A hb i (show n i ≤ N by dsimp [N]; omega)).trans_lt (hn i)
  let v : ι → ℝ := fun i => ∑ k ∈ Finset.range N,substochIter15 A k i
  have hv (i : ι) : 0 < v i := by
    have he : substochIter15 A 0 i ≤ v i := Finset.single_le_sum
      (fun k _ => substoch_nonneg15 A k i) (Finset.mem_range.mpr hN)
    change 1 ≤ v i at he
    linarith
  apply permanent_weighted_nonzero15 A hd v hv
  intro i
  have he : (∑ j ∈ Finset.univ.erase i,‖A i j‖*v j) = ∑ k ∈ Finset.range N,substochIter15 A (k+1) i := by
    dsimp [v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [he]
  have h1 := Finset.sum_range_succ (fun k => substochIter15 A k i) N
  have h2 : (∑ k ∈ Finset.range (N+1),substochIter15 A k i)=(∑ k ∈ Finset.range N,substochIter15 A (k+1) i)+1 := by
    first | exact Finset.sum_range_succ' (fun k => substochIter15 A k i) N
          | rw [Finset.sum_range_succ']; simp [substochIter15, add_comm]
  change (∑ k ∈ Finset.range (N+1),substochIter15 A k i)=v i+substochIter15 A N i at h1
  linarith only [h1,h2,hNt i]

-- Row replacement retains the diagonal and all other rows.
def replaceOffdiag15 {ι : Type*} [DecidableEq ι] (A : ι → ι → ℂ) (p : ι)
    (b : ι → ℂ) : ι → ι → ℂ :=
  fun i j => if i=p ∧ j ≠ p then b j else A i j

theorem replaceOffdiag_expansion15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (p : ι) (b : ι → ℂ) :
    permanent15 (replaceOffdiag15 A p b) = A p p*permRowCoeff15 A p p+
      ∑ j ∈ Finset.univ.erase p, b j*permRowCoeff15 A p j := by
  classical
  let B := replaceOffdiag15 A p b
  have hco (j : ι) : permRowCoeff15 B p j=permRowCoeff15 A p j := by
    unfold permRowCoeff15
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.prod_congr rfl
    intro k hk
    simp [B,replaceOffdiag15,(Finset.mem_erase.mp hk).1]
  change permanent15 B = _
  rw [permanent_row_expansion15 B p]
  simp_rw [hco]
  calc
    _ = (∑ j ∈ Finset.univ.erase p, B p j*permRowCoeff15 A p j)+B p p*permRowCoeff15 A p p :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ p)).symm
    _ = B p p*permRowCoeff15 A p p+(∑ j ∈ Finset.univ.erase p, B p j*permRowCoeff15 A p j) := by rw [add_comm]
    _ = _ := by
      congr 1
      · simp [B,replaceOffdiag15]
      · apply Finset.sum_congr rfl
        intro j hj
        simp [B,replaceOffdiag15,(Finset.mem_erase.mp hj).1]

-- Strictly decreasing the pivot row produces a nonzero permanent, even
-- when the other rows are only weakly diagonally dominant.
theorem replaceOffdiag_nonzero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (p : ι) (hr : ∀ i,ReachesPivot15 A p i) (b : ι → ℂ)
    (hbs : (∑ j ∈ Finset.univ.erase p,‖b j‖) < 1) :
    permanent15 (replaceOffdiag15 A p b) ≠ 0 := by
  classical
  let B := replaceOffdiag15 A p b
  have hrow (i : ι) (hi : i ≠ p) : B i=A i := by funext j; simp [B,replaceOffdiag15,hi]
  have hp : (∑ j ∈ Finset.univ.erase p,‖B p j‖) < 1 := by
    convert hbs using 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [B,replaceOffdiag15,(Finset.mem_erase.mp hj).1]
  apply permanent_reachable_nonzero15 B (fun i => by simp [B,replaceOffdiag15,hd]) _ p hp
    (fun i => reaches_replace_pivot15 A B p hrow i (hr i))
  intro i
  by_cases hi : i=p
  · subst i; exact hp.le
  · rw [hrow i hi]; exact hb i

-- Exact phase of each summand in a vanishing row expansion. The real
-- part proof avoids a separate complex equality-in-triangle theorem.
theorem zero_weighted_row_phase15 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a c : ι → ℂ) (C : ℂ) (hC : C ≠ 0)
    (hb : (∑ j ∈ s,‖a j‖) ≤ 1) (hc : ∀ j∈s,‖c j‖ ≤ ‖C‖)
    (he : C+∑ j∈s,a j*c j=0) (j : ι) (hj : j∈s) (haj : a j ≠ 0) :
    C+(a j/(‖a j‖:ℂ))*c j=0 := by
  classical
  let f : ι → ℂ := fun i => -(a i*c i)/C
  have hf (i : ι) (hi : i∈s) : ‖f i‖ ≤ ‖a i‖ := by
    simp only [f,norm_div,norm_neg,norm_mul]
    apply (div_le_iff₀ (norm_pos_iff.mpr hC)).2
    exact mul_le_mul_of_nonneg_left (hc i hi) (norm_nonneg _)
  have hsum : (∑ i∈s,f i)=1 := by
    dsimp [f]
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
    have hs : (∑ i∈s,a i*c i)=-C := by linear_combination he
    rw [hs,neg_neg,div_self hC]
  have hre : (∑ i∈s,(f i).re)=1 := by
    have h := congrArg Complex.re hsum
    simpa only [Complex.re_sum,Complex.one_re] using h
  have hnon (i : ι) (hi : i∈s) : 0 ≤ ‖a i‖-(f i).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hf i hi))
  have hz : (∑ i∈s, (‖a i‖-(f i).re))=0 := by
    rw [Finset.sum_sub_distrib,hre]
    have h := Finset.sum_nonneg (fun i hi => hnon i hi)
    rw [Finset.sum_sub_distrib,hre] at h
    linarith only [h,hb]
  have hj0 : ‖a j‖-(f j).re=0 := by
    have hh := Finset.single_le_sum (fun i hi => hnon i hi) hj
    rw [hz] at hh
    exact le_antisymm hh (hnon j hj)
  have hreal : (f j).re=‖a j‖ := by linarith only [hj0]
  have him : (f j).im=0 := by
    have hh := pow_le_pow_left₀ (norm_nonneg (f j)) (hf j hj) 2
    rw [Complex.sq_norm,Complex.normSq_apply,hreal] at hh
    nlinarith only [hh,sq_nonneg (f j).im]
  have heq : f j=(‖a j‖:ℂ) := by
    apply Complex.ext <;> simp [hreal,him]
  change -(a j*c j)/C=(‖a j‖:ℂ) at heq
  have h := (div_eq_iff hC).1 heq
  have hn : (‖a j‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr haj).ne'
  field_simp [hn]
  linear_combination -h

-- Prescribed row concentration, retaining the phase of any existing
-- nonzero entry. All other rows must reach the pivot, not necessarily be
-- strictly dominant. This is the exact boundary operation of the manuscript.
theorem permanent_phase_concentrate15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (hd : ∀ i,A i i=1)
    (hb : ∀ i,(∑ j ∈ Finset.univ.erase i,‖A i j‖) ≤ 1)
    (p j : ι) (hj : j ≠ p) (haj : A p j ≠ 0) (hr : ∀ i,ReachesPivot15 A p i)
    (hz : permanent15 A=0) :
    permanent15 (replaceOffdiag15 A p (fun k => if k=j then A p j/(‖A p j‖:ℂ) else 0))=0 := by
  classical
  let C := permRowCoeff15 A p p
  let c := permRowCoeff15 A p
  let s := Finset.univ.erase p
  have hC : C ≠ 0 := by
    have hh := replaceOffdiag_nonzero15 A hd hb p hr (fun _ => 0) (by simp)
    rw [replaceOffdiag_expansion15,hd] at hh
    simpa [C] using hh
  have hc (k : ι) (hk : k∈s) : ‖c k‖ ≤ ‖C‖ := by
    by_contra! hn
    have hcn : c k ≠ 0 := norm_pos_iff.mp ((norm_nonneg C).trans_lt hn)
    let b : ι → ℂ := fun l => if l=k then -C/c k else 0
    have hsum : (∑ l ∈ s,‖b l‖)=‖C‖/‖c k‖ := by
      rw [Finset.sum_eq_single k]
      · simp [b,norm_div]
      · intro l _ hl; simp [b,hl]
      · intro h; exact (h hk).elim
    have hlt : (∑ l ∈ s,‖b l‖) < 1 := by rw [hsum]; exact (div_lt_one (norm_pos_iff.mpr hcn)).2 hn
    have hne := replaceOffdiag_nonzero15 A hd hb p hr b hlt
    apply hne
    rw [replaceOffdiag_expansion15,hd,one_mul]
    change C+∑ l ∈ s,b l*c l=0
    rw [Finset.sum_eq_single k]
    · simp only [b,if_pos rfl]; field_simp [hcn] <;> ring
    · intro l _ hl; simp [b,hl]
    · intro h; exact (h hk).elim
  have he : C+∑ k∈s,A p k*c k=0 := by
    have hh := (Finset.sum_erase_add Finset.univ (fun k => A p k*permRowCoeff15 A p k) (Finset.mem_univ p))
    rw [← permanent_row_expansion15 A p, hz] at hh
    dsimp only at hh
    rw [hd p,one_mul] at hh
    change (∑ k∈s,A p k*c k)+C=0 at hh
    rw [add_comm] at hh
    exact hh
  have hj' : j∈s := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩
  have hh := zero_weighted_row_phase15 s (A p) c C hC (hb p) hc he j hj' haj
  rw [replaceOffdiag_expansion15,hd,one_mul]
  change C+∑ k∈s,(if k=j then A p j/(‖A p j‖:ℂ) else 0)*c k=0
  rw [Finset.sum_eq_single j]
  · simpa using hh
  · intro k _ hk; simp [hk]
  · intro h; exact (h hj').elim

/-! Apply the prescribed concentration to the constant-off-diagonal rows
of diag(q)+J-I. In the intermediate stages unprocessed rows remain dense. -/

def mixedRows15 {ι : Type*} [DecidableEq ι] (b η : ι → ℂ) (s : Finset ι) (f : ι → ι) : ι → ι → ℂ :=
  fun i j => if j=i then 1 else if i∈s then (if j=f i then η i else 0) else b i

theorem mixed_diag15 {ι : Type*} [DecidableEq ι] (b η : ι → ℂ) (s : Finset ι) (f : ι → ι) (i : ι) :
    mixedRows15 b η s f i i=1 := by simp [mixedRows15]

theorem mixed_budget15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (s : Finset ι) (f : ι → ι)
    (hb : ∀ i, ((Fintype.card ι:ℝ)-1)*‖b i‖ ≤ 1) (hη : ∀ i,‖η i‖ ≤ 1)
    (hn : 0 < Fintype.card ι) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, ‖mixedRows15 b η s f i j‖) ≤ 1 := by
  classical
  have hcard : ((Finset.univ.erase i : Finset ι).card:ℝ)=(Fintype.card ι:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Nat.cast_sub (by omega)]
    norm_num
  by_cases hi : i∈s
  · by_cases hfi : f i=i
    · have he : (∑ j ∈ Finset.univ.erase i, ‖mixedRows15 b η s f i j‖)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [mixedRows15,hi,hfi,(Finset.mem_erase.mp hj).1]
      rw [he]; norm_num
    · rw [Finset.sum_eq_single (f i)]
      · simpa [mixedRows15,hi,hfi] using hη i
      · intro j hj hne
        simp [mixedRows15,hi,hne,(Finset.mem_erase.mp hj).1]
      · intro hh
        exact (hh (Finset.mem_erase.mpr ⟨hfi,Finset.mem_univ _⟩)).elim
  · calc
      _ = ∑ j ∈ Finset.univ.erase i, ‖b i‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [mixedRows15,hi,(Finset.mem_erase.mp hj).1]
      _ = ((Fintype.card ι:ℝ)-1)*‖b i‖ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact congrArg (fun v : ℝ => v * ‖b i‖) hcard
      _ ≤ 1 := hb i

theorem mixed_concentrate15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (s : Finset ι) (f : ι → ι) (i : ι) (hi : i∉s) (hfi : f i ≠ i)
    (hb : ∀ i, ((Fintype.card ι:ℝ)-1)*‖b i‖ ≤ 1) (hη : ∀ i,‖η i‖ ≤ 1)
    (hphase : ∀ i,η i=b i/(‖b i‖:ℂ)) (hbne : ∀ i,b i ≠ 0) (hn : 0 < Fintype.card ι)
    (hr : ∀ k,ReachesPivot15 (mixedRows15 b η s f) i k)
    (hz : permanent15 (mixedRows15 b η s f)=0) :
    permanent15 (mixedRows15 b η (insert i s) f)=0 := by
  let A := mixedRows15 b η s f
  have he : A i (f i)=b i := by simp [A,mixedRows15,hi,hfi]
  have hz' := permanent_phase_concentrate15 A (mixed_diag15 b η s f)
    (mixed_budget15 b η s f hb hη hn) i (f i) hfi (he.symm ▸ hbne i) hr hz
  have heq : replaceOffdiag15 A i (fun k => if k=f i then A i (f i)/(‖A i (f i)‖:ℂ) else 0) =
      mixedRows15 b η (insert i s) f := by
    funext k j
    by_cases hk : k=i
    · subst k
      by_cases hj : j=i
      · subst j; simp [A,replaceOffdiag15,mixedRows15]
      · simp [A,replaceOffdiag15,mixedRows15,hj,he,hi,hphase]
    · simp [A,replaceOffdiag15,mixedRows15,hk]
  rw [heq] at hz'
  exact hz'

-- For a star construction rooted at p, every unprocessed pivot is
-- reachable via p (which itself has not been processed).
theorem mixed_star_reaches15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (s : Finset ι) (f : ι → ι) (p i : ι)
    (hp : p∉s) (hi : i∉s) (hf : ∀ k∈s,f k=p)
    (hbne : ∀ k,b k ≠ 0) (hηne : ∀ k,η k ≠ 0) :
    ∀ k,ReachesPivot15 (mixedRows15 b η s f) i k := by
  intro k
  by_cases hk : k=i
  · subst k; exact ReachesPivot15.here
  · by_cases hks : k∈s
    · have hkp : k ≠ p := by intro he; subst k; exact hp hks
      have he : mixedRows15 b η s f k p ≠ 0 := by simp [mixedRows15,Ne.symm hkp,hks,hf k hks,hηne]
      apply ReachesPivot15.step k p hkp he
      by_cases hpi : p=i
      · subst p; exact ReachesPivot15.here
      · apply ReachesPivot15.step p i hpi _ ReachesPivot15.here
        simp [mixedRows15,Ne.symm hpi,hp,hbne]
    · apply ReachesPivot15.step k i hk _ ReachesPivot15.here
      simp [mixedRows15,Ne.symm hk,hks,hbne]

theorem mixed_star_zero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (s : Finset ι) (f : ι → ι) (p : ι)
    (hp : p∉s) (hf : ∀ k∈s,f k=p)
    (hb : ∀ i, ((Fintype.card ι:ℝ)-1)*‖b i‖ ≤ 1) (hη : ∀ i,‖η i‖ ≤ 1)
    (hphase : ∀ i,η i=b i/(‖b i‖:ℂ)) (hbne : ∀ i,b i ≠ 0) (hηne : ∀ i,η i ≠ 0)
    (hn : 0 < Fintype.card ι) (hz : permanent15 (mixedRows15 b η ∅ f)=0) :
    permanent15 (mixedRows15 b η s f)=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hz
  | @insert i s hi ih =>
    have hp' : p∉s := fun h => hp (Finset.mem_insert_of_mem h)
    have hip : i ≠ p := by intro he; subst i; exact hp (Finset.mem_insert_self _ _)
    have hf' (k : ι) (hk : k∈s) : f k=p := hf k (Finset.mem_insert_of_mem hk)
    have hfi : f i ≠ i := by rw [hf i (Finset.mem_insert_self _ _)]; exact Ne.symm hip
    exact mixed_concentrate15 b η s f i hi hfi hb hη hphase hbne hn
      (mixed_star_reaches15 b η s f p i hp' hi hf' hbne hηne) (ih hp' hf')

-- Once all rows have been concentrated, each moved vertex in a supported
-- permutation must follow f. Every image of a moved vertex is moved too.
theorem concentrated_perm_step15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (f : ι → ι) (σ : Equiv.Perm ι)
    (hσ : permWeight15 (mixedRows15 b η Finset.univ f) σ ≠ 0) (i : ι) (hi : σ i ≠ i) :
    σ i=f i ∧ σ (f i) ≠ f i := by
  have he := (permWeight_ne15 _ _).1 hσ i
  have hf : σ i=f i := by
    by_contra hn
    exact he (by simp [mixedRows15,hi,hn])
  refine ⟨hf,?_⟩
  intro hz
  exact hi (hf.trans (σ.injective (hf.trans hz.symm)).symm)

-- Generic evaluation of a concentrated matrix if its only supported
-- permutations are the identity and a specified cycle.
theorem concentrated_permanent_two_terms15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (f : ι → ι) (σ : Equiv.Perm ι) (hσ : σ ≠ 1)
    (hall : ∀ τ : Equiv.Perm ι, permWeight15 (mixedRows15 b η Finset.univ f) τ ≠ 0 → τ=1 ∨ τ=σ) :
    permanent15 (mixedRows15 b η Finset.univ f)=1+permWeight15 (mixedRows15 b η Finset.univ f) σ := by
  classical
  let A := mixedRows15 b η Finset.univ f
  have he : permanent15 A = ∑ τ ∈ ({1,σ}:Finset (Equiv.Perm ι)),permWeight15 A τ := by
    unfold permanent15
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro τ _ ht
    by_contra hn
    exact ht (by simpa using hall τ hn)
  rw [he,Finset.sum_pair (Ne.symm hσ)]
  simp [permWeight15,A,mixedRows15]

-- Pair cycle. All other vertices point towards p, and cannot be moved
-- in a supported permutation because the predecessor j already maps to p.
theorem pair_cycle_permanent15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (p j : ι) (hpj : p ≠ j) :
    permanent15 (mixedRows15 b η Finset.univ (fun i => if i=p then j else p))=1+η p*η j := by
  classical
  let f : ι → ι := fun i => if i=p then j else p
  let A := mixedRows15 b η Finset.univ f
  let σ : Equiv.Perm ι := Equiv.swap p j
  have hσ : σ ≠ 1 := by
    intro he
    have hh := congrArg (fun τ : Equiv.Perm ι => τ p) he
    exact hpj (by simpa [σ] using hh.symm)
  have hall (τ : Equiv.Perm ι) (ht : permWeight15 A τ ≠ 0) : τ=1 ∨ τ=σ := by
    have hstep (i : ι) (hi : τ i ≠ i) := concentrated_perm_step15 b η f τ ht i hi
    have hfix (i : ι) (hip : i ≠ p) (hij : i ≠ j) : τ i=i := by
      by_contra hn
      have h1 := hstep i hn
      simp [f,hip] at h1
      have h2 := hstep p h1.2
      simp [f] at h2
      have h3 := hstep j h2.2
      simp [f,Ne.symm hpj] at h3
      exact hij (τ.injective (h1.1.trans h3.1.symm))
    by_cases hp : τ p=p
    · left
      ext i
      change τ i=i
      by_cases hip : i=p
      · subst i; exact hp
      · by_cases hij : i=j
        · subst i
          by_contra hn
          have h := hstep j hn
          simp [f,Ne.symm hpj] at h
          exact h.2 hp
        · exact hfix i hip hij
    · right
      have h1 := hstep p hp
      simp [f] at h1
      have h2 := hstep j h1.2
      simp [f,Ne.symm hpj] at h2
      ext i
      change τ i=σ i
      by_cases hip : i=p
      · subst i; simpa [σ] using h1.1
      · by_cases hij : i=j
        · subst i; simpa [σ] using h2.1
        · rw [hfix i hip hij]
          simp [σ,Equiv.swap_apply_of_ne_of_ne,hip,hij]
  have he := concentrated_permanent_two_terms15 b η f σ hσ hall
  have hw : permWeight15 A σ=η p*η j := by
    unfold permWeight15
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
    have hjmem : j∈(Finset.univ.erase p : Finset ι) := Finset.mem_erase.mpr ⟨Ne.symm hpj,Finset.mem_univ j⟩
    rw [← Finset.prod_erase_mul _ _ hjmem]
    have hz : (∏ i ∈ (Finset.univ.erase p).erase j,A i (σ i))=1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hij := (Finset.mem_erase.mp hi).1
      have hip := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hip hij]
      exact mixed_diag15 b η _ f i
    rw [hz]
    simp [A,σ,f,mixedRows15,hpj,Ne.symm hpj] <;> ring
  rw [hw] at he
  exact he

-- Three-cycle version, with p→j→l→p and all other rows pointing to p.
theorem triple_cycle_permanent15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (p j l : ι) (hpj : p ≠ j) (hpl : p ≠ l) (hjl : j ≠ l) :
    permanent15 (mixedRows15 b η Finset.univ (fun i => if i=p then j else if i=j then l else p))=
      1+η p*η j*η l := by
  classical
  let f : ι → ι := fun i => if i=p then j else if i=j then l else p
  let A := mixedRows15 b η Finset.univ f
  let σ : Equiv.Perm ι := Equiv.swap p l * Equiv.swap p j
  have hσp : σ p=j := by simp [σ,Equiv.swap_apply_of_ne_of_ne,Ne.symm hpj,hjl]
  have hσj : σ j=l := by simp [σ]
  have hσl : σ l=p := by simp [σ,Equiv.swap_apply_of_ne_of_ne,Ne.symm hpl,Ne.symm hjl]
  have hσo (i : ι) (hip : i ≠ p) (hij : i ≠ j) (hil : i ≠ l) : σ i=i := by
    change (Equiv.swap p l) ((Equiv.swap p j) i)=i
    rw [Equiv.swap_apply_of_ne_of_ne hip hij,Equiv.swap_apply_of_ne_of_ne hip hil]
  have hσ : σ ≠ 1 := by
    intro he
    have hh := congrArg (fun τ : Equiv.Perm ι => τ p) he
    change σ p = p at hh
    rw [hσp] at hh
    exact hpj hh.symm
  have hall (τ : Equiv.Perm ι) (ht : permWeight15 A τ ≠ 0) : τ=1 ∨ τ=σ := by
    have hstep (i : ι) (hi : τ i ≠ i) := concentrated_perm_step15 b η f τ ht i hi
    have hp_step (hi : τ p ≠ p) : τ p=j ∧ τ j ≠ j := by simpa [f] using hstep p hi
    have hj_step (hi : τ j ≠ j) : τ j=l ∧ τ l ≠ l := by simpa [f,Ne.symm hpj] using hstep j hi
    have hl_step (hi : τ l ≠ l) : τ l=p ∧ τ p ≠ p := by simpa [f,Ne.symm hpl,Ne.symm hjl] using hstep l hi
    have hfix (i : ι) (hip : i ≠ p) (hij : i ≠ j) (hil : i ≠ l) : τ i=i := by
      by_contra hn
      have h1 : τ i=p ∧ τ p ≠ p := by simpa [f,hip,hij] using hstep i hn
      have h2 := hl_step (hj_step (hp_step h1.2).2).2
      exact hil (τ.injective (h1.1.trans h2.1.symm))
    by_cases hp : τ p=p
    · left
      ext i
      change τ i=i
      by_cases hip : i=p
      · subst i; exact hp
      · by_cases hij : i=j
        · subst i; by_contra hn; exact (hl_step (hj_step hn).2).2 hp
        · by_cases hil : i=l
          · subst i; by_contra hn; exact (hl_step hn).2 hp
          · exact hfix i hip hij hil
    · right
      have h1 := hp_step hp
      have h2 := hj_step h1.2
      have h3 := hl_step h2.2
      ext i
      by_cases hip : i=p
      · subst i; exact h1.1.trans hσp.symm
      · by_cases hij : i=j
        · subst i; exact h2.1.trans hσj.symm
        · by_cases hil : i=l
          · subst i; exact h3.1.trans hσl.symm
          · exact (hfix i hip hij hil).trans (hσo i hip hij hil).symm
  have he := concentrated_permanent_two_terms15 b η f σ hσ hall
  have hw : permWeight15 A σ=η p*η j*η l := by
    unfold permWeight15
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
    have hjmem : j∈(Finset.univ.erase p : Finset ι) := Finset.mem_erase.mpr ⟨Ne.symm hpj,Finset.mem_univ j⟩
    rw [← Finset.prod_erase_mul _ _ hjmem]
    have hlmem : l∈((Finset.univ.erase p).erase j : Finset ι) := Finset.mem_erase.mpr ⟨Ne.symm hjl,Finset.mem_erase.mpr ⟨Ne.symm hpl,Finset.mem_univ l⟩⟩
    rw [← Finset.prod_erase_mul _ _ hlmem]
    have hz : (∏ i ∈ ((Finset.univ.erase p).erase j).erase l,A i (σ i))=1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hil := (Finset.mem_erase.mp hi).1
      have hj' := Finset.mem_erase.mp (Finset.mem_erase.mp hi).2
      have hip := (Finset.mem_erase.mp hj'.2).1
      rw [hσo i hip hj'.1 hil]
      exact mixed_diag15 b η _ f i
    rw [hz,hσp,hσj,hσl]
    simp [A,f,mixedRows15,hpj,hpl,hjl,Ne.symm hpj,Ne.symm hpl,Ne.symm hjl] <;> ring
  rw [hw] at he
  exact he

-- A zero dense permanent forces every prescribed pair cycle to vanish.
theorem mixed_pair_zero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (p j : ι) (hpj : p ≠ j)
    (hb : ∀ i,((Fintype.card ι:ℝ)-1)*‖b i‖ ≤ 1) (hη : ∀ i,‖η i‖ ≤ 1)
    (hphase : ∀ i,η i=b i/(‖b i‖:ℂ)) (hbne : ∀ i,b i ≠ 0) (hηne : ∀ i,η i ≠ 0)
    (hn : 0 < Fintype.card ι) (hz : permanent15 (fun i j => if j=i then 1 else b i)=0) :
    η p*η j= -1 := by
  classical
  let f : ι → ι := fun i => if i=p then j else p
  let s : Finset ι := Finset.univ.erase p
  have hp : p∉s := by simp [s]
  have hf (k : ι) (hk : k∈s) : f k=p := by simp [f,(Finset.mem_erase.mp hk).1]
  have hz0 : permanent15 (mixedRows15 b η ∅ f)=0 := by simpa [mixedRows15] using hz
  have hstar := mixed_star_zero15 b η s f p hp hf hb hη hphase hbne hηne hn hz0
  have hlast := mixed_concentrate15 b η s f p hp (by simp [f,Ne.symm hpj]) hb hη hphase hbne hn
    (mixed_star_reaches15 b η s f p p hp hp hf hbne hηne) hstar
  have hs : insert p s=Finset.univ := Finset.insert_erase (Finset.mem_univ p)
  rw [hs] at hlast
  change permanent15 (mixedRows15 b η Finset.univ (fun i => if i=p then j else p))=0 at hlast
  rw [pair_cycle_permanent15 b η p j hpj] at hlast
  linear_combination hlast

-- The analogous prescribed three-cycle construction.
theorem mixed_triple_zero15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b η : ι → ℂ) (p j l : ι) (hpj : p ≠ j) (hpl : p ≠ l) (hjl : j ≠ l)
    (hb : ∀ i,((Fintype.card ι:ℝ)-1)*‖b i‖ ≤ 1) (hη : ∀ i,‖η i‖ ≤ 1)
    (hphase : ∀ i,η i=b i/(‖b i‖:ℂ)) (hbne : ∀ i,b i ≠ 0) (hηne : ∀ i,η i ≠ 0)
    (hn : 0 < Fintype.card ι) (hz : permanent15 (fun i j => if j=i then 1 else b i)=0) :
    η p*η j*η l= -1 := by
  classical
  let f : ι → ι := fun i => if i=p then j else if i=j then l else p
  let s : Finset ι := (Finset.univ.erase p).erase j
  have hp : p∉s := by simp [s]
  have hj : j∉s := by simp [s]
  have hf (k : ι) (hk : k∈s) : f k=p := by
    have hk' := Finset.mem_erase.mp hk
    simp [f,hk'.1,(Finset.mem_erase.mp hk'.2).1]
  have hz0 : permanent15 (mixedRows15 b η ∅ f)=0 := by simpa [mixedRows15] using hz
  have hstar := mixed_star_zero15 b η s f p hp hf hb hη hphase hbne hηne hn hz0
  have hzj := mixed_concentrate15 b η s f j hj (by simp [f,Ne.symm hpj,Ne.symm hjl]) hb hη hphase hbne hn
    (mixed_star_reaches15 b η s f p j hp hj hf hbne hηne) hstar
  let s' : Finset ι := insert j s
  have hp' : p∉s' := by simp [s',hpj,hp]
  have hl' : l∈s' := by simp [s',s,Ne.symm hpl,Ne.symm hjl]
  have hreach : ∀ i,ReachesPivot15 (mixedRows15 b η s' f) p i := by
    intro i
    by_cases hi : i=p
    · subst i; exact ReachesPivot15.here
    · by_cases hij : i=j
      · subst i
        refine ReachesPivot15.step j l hjl ?_ ?_
        · simp [mixedRows15,s',Ne.symm hpj,Ne.symm hjl,f,hηne]
        · apply ReachesPivot15.step l p (Ne.symm hpl) _ ReachesPivot15.here
          simp [mixedRows15,f,hpl,Ne.symm hpl,Ne.symm hjl,hl',hηne]
      · apply ReachesPivot15.step i p hi _ ReachesPivot15.here
        by_cases his : i∈s'
        · simp [mixedRows15,f,hi,hij,his,Ne.symm hi,hηne]
        · simp [mixedRows15,Ne.symm hi,his,hbne]
  have hzlast := mixed_concentrate15 b η s' f p hp' (by simp [f,Ne.symm hpj]) hb hη hphase hbne hn hreach hzj
  have hs : insert p s'=Finset.univ := by
    ext i
    by_cases hip : i=p <;> by_cases hij : i=j <;> simp [s',s,hip,hij]
  rw [hs] at hzlast
  change permanent15 (mixedRows15 b η Finset.univ (fun i => if i=p then j else if i=j then l else p))=0 at hzlast
  rw [triple_cycle_permanent15 b η p j l hpj hpl hjl] at hzlast
  linear_combination hzlast

-- Weak dominance suffices for dense constant rows when at least three
-- vertices exist. This is the strict boundary needed for d ≥ 3 in the paper.
theorem permanent_dense_nonzero_fin15 (d : ℕ) (hd : 3 ≤ d) (b : Fin d → ℂ)
    (hbne : ∀ i,b i ≠ 0) (hb : ∀ i, ((d:ℝ)-1)*‖b i‖ ≤ 1) :
    permanent15 (fun i j : Fin d => if j=i then 1 else b i) ≠ 0 := by
  classical
  intro hz
  let η : Fin d → ℂ := fun i => b i/(‖b i‖:ℂ)
  have hη (i : Fin d) : ‖η i‖=1 := by
    have hn : ‖b i‖ ≠ 0 := (norm_pos_iff.mpr (hbne i)).ne'
    rw [show η i=b i/(‖b i‖:ℂ) from rfl,norm_div,Complex.norm_of_nonneg (norm_nonneg (b i)),div_self hn]
  have hηne (i : Fin d) : η i ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hη]; norm_num
  have hb' : ∀ i,((Fintype.card (Fin d):ℝ)-1)*‖b i‖ ≤ 1 := by simpa using hb
  have hn : 0 < Fintype.card (Fin d) := by simpa using (show 0 < d by omega)
  let p : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let l : Fin d := ⟨2,by omega⟩
  have hpj : p ≠ j := by intro h; have := congrArg Fin.val h; simp [p,j] at this
  have hpl : p ≠ l := by intro h; have := congrArg Fin.val h; simp [p,l] at this
  have hjl : j ≠ l := by intro h; have := congrArg Fin.val h; simp [j,l] at this
  have hpq := mixed_pair_zero15 b η p j hpj hb' (fun i => (hη i).le) (fun _ => rfl) hbne hηne hn hz
  have hpr := mixed_pair_zero15 b η p l hpl hb' (fun i => (hη i).le) (fun _ => rfl) hbne hηne hn hz
  have hqr := mixed_pair_zero15 b η j l hjl hb' (fun i => (hη i).le) (fun _ => rfl) hbne hηne hn hz
  have ht := mixed_triple_zero15 b η p j l hpj hpl hjl hb' (fun i => (hη i).le) (fun _ => rfl) hbne hηne hn hz
  rw [hpq] at ht
  have hl : η l=1 := by linear_combination -ht
  rw [hl,mul_one] at hpr hqr
  rw [hpr,hqr] at hpq
  norm_num at hpq

-- Unscaled matrix with diagonal q and every off-diagonal entry one.
def diagPlusOnes15 {ι : Type*} [DecidableEq ι] (q : ι → ℂ) : ι → ι → ℂ :=
  fun i j => if j=i then q i else 1

theorem permanent_diagPlusOnes_nonzero15 (d : ℕ) (hd : 3 ≤ d) (q : Fin d → ℂ)
    (hq : ∀ i,(d:ℝ)-1 ≤ ‖q i‖) : permanent15 (diagPlusOnes15 q) ≠ 0 := by
  classical
  have hd' : 0 < (d:ℝ)-1 := by
    have h : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  have hqne (i : Fin d) : q i ≠ 0 := norm_pos_iff.mp (hd'.trans_le (hq i))
  let b : Fin d → ℂ := fun i => (q i)⁻¹
  have hbne (i : Fin d) : b i ≠ 0 := inv_ne_zero (hqne i)
  have hb (i : Fin d) : ((d:ℝ)-1)*‖b i‖ ≤ 1 := by
    dsimp [b]
    rw [norm_inv,← div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.mpr (hqne i))).2 (hq i)
  have hne := permanent_dense_nonzero_fin15 d hd b hbne hb
  have he : permanent15 (diagPlusOnes15 q) = (∏ i,q i)*permanent15 (fun i j : Fin d => if j=i then 1 else b i) := by
    unfold permanent15
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : σ i=i
    · simp [diagPlusOnes15,hi]
    · simp [diagPlusOnes15,hi,b,hqne i]
  rw [he]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hqne i)) hne

/-! Circle moments for finite lists of roots. These are sufficient for the
macro argument; we need no assumed general Rouché or argument principle. -/

def circleMoment15 {ι : Type*} [Fintype ι] (z : ι → ℂ) (c : ℂ) (R : ℝ) (l : ℕ) : ℂ :=
  ∑ i, if dist (z i) c < R then (z i)^l else 0

def resolvent15 {ι : Type*} [Fintype ι] (z : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i, (t-z i)⁻¹

theorem circle_integral_one_pole15 (c w : ℂ) (R : ℝ) (hR : 0 < R)
    (hw : dist w c ≠ R) (l : ℕ) :
    circleIntegral (fun z : ℂ => z^l/(z-w)) c R =
      (2*↑Real.pi*Complex.I:ℂ)*(if dist w c < R then w^l else 0) := by
  by_cases hi : dist w c < R
  · have hp : DifferentiableOn ℂ (fun z : ℂ => z^l) (Metric.closedBall c R) :=
      (differentiable_id.pow l).differentiableOn
    have h := hp.circleIntegral_sub_inv_smul (show w∈Metric.ball c R from hi)
    simpa only [smul_eq_mul,← div_eq_inv_mul,if_pos hi] using h
  · have ho : R < dist w c := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm hw)
    have hne (z : ℂ) (hz : z∈Metric.closedBall c R) : z-w ≠ 0 := by
      intro he
      have he' := sub_eq_zero.mp he
      subst z
      exact (not_le_of_gt ho) hz
    have hd (z : ℂ) (hz : z∈Metric.closedBall c R) :
        DifferentiableAt ℂ (fun z : ℂ => z^l/(z-w)) z :=
      (differentiableAt_id.pow l).div (differentiableAt_id.sub_const w) (hne z hz)
    have hc : ContinuousOn (fun z : ℂ => z^l/(z-w)) (Metric.closedBall c R) :=
      fun z hz => (hd z hz).continuousAt.continuousWithinAt
    have hh := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      (Set.countable_empty : (∅ : Set ℂ).Countable) hc
      (fun z hz => hd z (Metric.ball_subset_closedBall hz.1))
    simpa only [if_neg hi,mul_zero] using hh

-- The pinned CircleIntegral API has addition but not a finite-sum lemma.
-- This version follows by finite induction and continuity on the circle.
theorem circle_integral_finset_sum15 {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ i∈s, ContinuousOn (f i) (Metric.sphere c R)) :
    circleIntegral (fun z => ∑ i∈s,f i z) c R = ∑ i∈s,circleIntegral (f i) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs (j : ι) (hj : j∈s) := hf j (Finset.mem_insert_of_mem hj)
    have hsc : ContinuousOn (fun z => ∑ j∈s,f j z) (Metric.sphere c R) := by
      exact continuousOn_finset_sum _ hfs
    simp only [Finset.sum_insert hi]
    rw [circleIntegral.integral_add (hfi.circleIntegrable hR) (hsc.circleIntegrable hR),ih hfs]

theorem pole_continuousOn_sphere15 (c w : ℂ) (R : ℝ) (hw : dist w c ≠ R) (l : ℕ) :
    ContinuousOn (fun z : ℂ => z^l/(z-w)) (Metric.sphere c R) := by
  intro z hz
  have hn : z-w ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    subst z
    exact hw hz
  exact ((differentiableAt_id.pow l).div (differentiableAt_id.sub_const w) hn).continuousAt.continuousWithinAt

-- Exact power sums of zeros inside a circle (multiplicities retained).
theorem circle_integral_resolvent15 {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R) (hw : ∀ i, dist (w i) c ≠ R) (l : ℕ) :
    circleIntegral (fun z => z^l*resolvent15 w z) c R =
      (2*↑Real.pi*Complex.I:ℂ)*circleMoment15 w c R l := by
  classical
  have he : (fun z : ℂ => z^l*resolvent15 w z) = fun z => ∑ i,z^l/(z-w i) := by
    funext z
    unfold resolvent15
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  rw [he,circle_integral_finset_sum15 Finset.univ (fun i z => z^l/(z-w i)) c R hR.le
    (fun i _ => pole_continuousOn_sphere15 c (w i) R (hw i) l)]
  simp_rw [circle_integral_one_pole15 c _ R hR (hw _) l]
  rw [← Finset.mul_sum]
  rfl

theorem resolvent_continuousOn_sphere15 {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (c : ℂ) (R : ℝ) (hw : ∀ i,dist (w i) c ≠ R) (l : ℕ) :
    ContinuousOn (fun z => z^l*resolvent15 w z) (Metric.sphere c R) := by
  have he : (fun z : ℂ => z^l*resolvent15 w z) = fun z => ∑ i,z^l/(z-w i) := by
    funext z
    unfold resolvent15
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  rw [he]
  exact continuousOn_finset_sum _ (fun i _ => pole_continuousOn_sphere15 c (w i) R (hw i) l)

-- Quantitative rational argument principle. Any poles outside the circle
-- contribute exactly zero, even when their number tends to infinity.
set_option maxHeartbeats 16000000 in
theorem circle_moment_difference15 {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (u : ι → ℂ) (v : κ → ℂ) (p : ν → ℂ) (c : ℂ) (R ε : ℝ) (hR : 0 < R)
    (hu : ∀ i,dist (u i) c ≠ R) (hv : ∀ i,dist (v i) c ≠ R) (hp : ∀ i,R < dist (p i) c)
    (he : ∀ z∈Metric.sphere c R, ‖resolvent15 u z-resolvent15 v z-resolvent15 p z‖ ≤ ε)
    (l : ℕ) : ‖circleMoment15 u c R l-circleMoment15 v c R l‖ ≤ R*((‖c‖+R)^l*ε) := by
  classical
  let f : ℂ → ℂ := fun z => z^l*(resolvent15 u z-resolvent15 v z-resolvent15 p z)
  have hp' (i : ν) : dist (p i) c ≠ R := (hp i).ne'
  have hpi : circleMoment15 p c R l=0 := by
    unfold circleMoment15
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt_of_gt (hp i)]
  have hi (w : ι → ℂ) (h : ∀ i,dist (w i) c ≠ R) : CircleIntegrable (fun z => z^l*resolvent15 w z) c R :=
    (resolvent_continuousOn_sphere15 w c R h l).circleIntegrable hR.le
  have hcu := hi u hu
  have hcv := (resolvent_continuousOn_sphere15 v c R hv l).circleIntegrable hR.le
  have hcp := (resolvent_continuousOn_sphere15 p c R hp' l).circleIntegrable hR.le
  have hInt : circleIntegral f c R=(2*↑Real.pi*Complex.I:ℂ)*(circleMoment15 u c R l-circleMoment15 v c R l) := by
    have hf : f=fun z => (z^l*resolvent15 u z-z^l*resolvent15 v z)-z^l*resolvent15 p z := by
      funext z; dsimp [f]; ring
    have hsub1 : circleIntegral (fun z => z^l*resolvent15 u z-z^l*resolvent15 v z) c R =
        circleIntegral (fun z => z^l*resolvent15 u z) c R - circleIntegral (fun z => z^l*resolvent15 v z) c R :=
      circleIntegral.integral_sub hcu hcv
    have hsub2 : circleIntegral (fun z => (z^l*resolvent15 u z-z^l*resolvent15 v z)-z^l*resolvent15 p z) c R =
        circleIntegral (fun z => z^l*resolvent15 u z-z^l*resolvent15 v z) c R - circleIntegral (fun z => z^l*resolvent15 p z) c R :=
      circleIntegral.integral_sub (hcu.sub hcv) hcp
    rw [hf,hsub2,hsub1]
    rw [circle_integral_resolvent15 u c R hR hu l]
    rw [circle_integral_resolvent15 v c R hR hv l]
    rw [circle_integral_resolvent15 p c R hR hp' l,hpi]
    ring
  have hb : ∀ z∈Metric.sphere c R, ‖f z‖ ≤ (‖c‖+R)^l*ε := by
    intro z hz
    have hz' : ‖z-c‖=R := by simpa only [Metric.mem_sphere,dist_eq_norm] using hz
    have hnorm : ‖z‖ ≤ ‖c‖+R := by
      have hh := norm_add_le (z-c) c
      rw [sub_add_cancel,hz',add_comm] at hh
      exact hh
    dsimp [f]
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (he z hz) (norm_nonneg _) (by positivity)
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hb
  rw [hInt,smul_eq_mul] at h
  have hn : (2*↑Real.pi*Complex.I:ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  rw [inv_mul_cancel_left₀ hn] at h
  exact h

-- Zeroth moment is exactly the number of roots inside.
theorem circleMoment_zero15 {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (c : ℂ) (R : ℝ) :
    circleMoment15 w c R 0 = ((Finset.univ.filter (fun i => dist (w i) c < R)).card:ℂ) := by
  classical
  unfold circleMoment15
  simp only [pow_zero,← Finset.sum_filter]
  simp

-- Exact count follows from a bound strictly less than one.
theorem circle_count_difference15 {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (u : ι → ℂ) (v : κ → ℂ) (p : ν → ℂ) (c : ℂ) (R ε : ℝ) (hR : 0 < R)
    (hu : ∀ i,dist (u i) c ≠ R) (hv : ∀ i,dist (v i) c ≠ R) (hp : ∀ i,R < dist (p i) c)
    (he : ∀ z∈Metric.sphere c R, ‖resolvent15 u z-resolvent15 v z-resolvent15 p z‖ ≤ ε)
    (hsmall : R*ε < 1) :
    (Finset.univ.filter (fun i => dist (u i) c < R)).card =
      (Finset.univ.filter (fun i => dist (v i) c < R)).card := by
  classical
  have h := circle_moment_difference15 u v p c R ε hR hu hv hp he 0
  simp only [pow_zero,one_mul,circleMoment_zero15] at h
  let a := (Finset.univ.filter (fun i => dist (u i) c < R)).card
  let b := (Finset.univ.filter (fun i => dist (v i) c < R)).card
  change ‖(a:ℂ)-(b:ℂ)‖ ≤ R*ε at h
  have hh : |(a:ℝ)-(b:ℝ)|<1 := by
    have h' := h.trans_lt hsmall
    have heq : ((a:ℂ)-(b:ℂ))=(((a:ℝ)-(b:ℝ):ℝ):ℂ) := by push_cast <;> rfl
    rw [heq,Complex.norm_real] at h'
    exact h'
  change a=b
  have h1 : (a:ℝ) < (b:ℝ)+1 := by have := (abs_lt.mp hh).2; linarith
  have h2 : (b:ℝ) < (a:ℝ)+1 := by have := (abs_lt.mp hh).1; linarith
  have ha : a < b+1 := by exact_mod_cast h1
  have hb : b < a+1 := by exact_mod_cast h2
  omega

-- Elementary stability estimate for logarithmic derivatives. The two
-- errors are absolute errors in the function and its first derivative.
theorem logderivative_perturbation15 (Q D E F : ℂ) (a M δ : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hQ : a ≤ ‖Q‖) (hD : ‖D‖ ≤ M)
    (hE : ‖E‖ ≤ δ) (hF : ‖F‖ ≤ δ) (hs : δ ≤ a/2) :
    ‖(D+F)/(Q+E)-D/Q‖ ≤ (2/a+2*M/a^2)*δ := by
  have hQne : Q ≠ 0 := norm_pos_iff.mp (ha.trans_le hQ)
  have hQE : a/2 ≤ ‖Q+E‖ := by
    have h := norm_sub_le (Q+E) E
    rw [add_sub_cancel_right] at h
    linarith only [h,hQ,hE,hs]
  have hQEn : Q+E ≠ 0 := norm_pos_iff.mp (by linarith only [ha,hQE])
  have he : (D+F)/(Q+E)-D/Q=F/(Q+E)-D*E/((Q+E)*Q) := by
    field_simp [hQne,hQEn] <;> ring
  rw [he]
  have h1 : ‖F/(Q+E)‖ ≤ 2/a*δ := by
    rw [norm_div]
    calc
      _ ≤ δ/‖Q+E‖ := div_le_div_of_nonneg_right hF (norm_nonneg _)
      _ ≤ δ/(a/2) := div_le_div_of_nonneg_left hδ (by positivity) hQE
      _=_ := by field_simp [ha.ne'] <;> ring
  have h2 : ‖D*E/((Q+E)*Q)‖ ≤ 2*M/a^2*δ := by
    rw [norm_div,norm_mul,norm_mul]
    have hden : a/2*a ≤ ‖Q+E‖*‖Q‖ := mul_le_mul hQE hQ ha.le (norm_nonneg _)
    have hnum : ‖D‖*‖E‖ ≤ M*δ := mul_le_mul hD hE (norm_nonneg _) hM
    calc
      _ ≤ (M*δ)/(‖Q+E‖*‖Q‖) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (M*δ)/(a/2*a) := div_le_div_of_nonneg_left (mul_nonneg hM hδ) (by positivity) hden
      _=_ := by field_simp [ha.ne'] <;> ring
  exact (norm_sub_le _ _).trans (by linarith only [h1,h2])

-- Two-root coefficient perturbation from the first two power sums. The
-- estimate stays linear in the perturbation even for coalescing roots.
theorem quadratic_coeff_from_moments15 (p q u v : ℂ) (R ε₁ ε₂ : ℝ)
    (hR : 0 ≤ R) (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (h1 : ‖(p+q)-(u+v)‖ ≤ ε₁) (h2 : ‖(p^2+q^2)-(u^2+v^2)‖ ≤ ε₂) :
    ‖p*q-u*v‖ ≤ 2*R*ε₁+ε₂/2 := by
  have hsum : ‖(p+q)+(u+v)‖ ≤ 4*R := by
    have h := norm_add_le (p+q) (u+v)
    have h' := norm_add_le p q
    have h'' := norm_add_le u v
    linarith only [h,h',h'',hp,hq,hu,hv]
  have he : (2:ℂ)*(p*q-u*v)=((p+q)-(u+v))*((p+q)+(u+v))-((p^2+q^2)-(u^2+v^2)) := by ring
  have h := norm_sub_le (((p+q)-(u+v))*((p+q)+(u+v))) ((p^2+q^2)-(u^2+v^2))
  rw [← he,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at h
  have hε : 0 ≤ ε₁ := (norm_nonneg _).trans h1
  have hb := mul_le_mul h1 hsum (norm_nonneg _) hε
  nlinarith only [h,hb,h2]

/-! Concrete estimates in the exceptional two-local-root branch. -/

def localP215 (m : ℝ) (x t : ℂ) : ℂ := (t-1)*(t-((m+1:ℝ):ℂ)*x+(m:ℂ))
def localP2D15 (m : ℝ) (x t : ℂ) : ℂ := (t-((m+1:ℝ):ℂ)*x+(m:ℂ))+(t-1)
def localQ015 (m : ℝ) (x t : ℂ) : ℂ := t^2-(m:ℂ)*(x-1)*t-x

def farCorrection15 {ι : Type*} [Fintype ι] (m : ℝ) (y : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i, y i/(t+(m:ℂ)-((m+1:ℝ):ℂ)*y i)

def farCorrectionD15 {ι : Type*} [Fintype ι] (m : ℝ) (y : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i, -y i/(t+(m:ℂ)-((m+1:ℝ):ℂ)*y i)^2

theorem localP2_deriv15 (m : ℝ) (x t : ℂ) : HasDerivAt (localP215 m x) (localP2D15 m x t) t := by
  have h := ((hasDerivAt_id' t).sub_const 1).mul (((hasDerivAt_id' t).sub_const (((m+1:ℝ):ℂ)*x)).add_const (m:ℂ))
  convert h using 1 <;> simp [localP215,localP2D15] <;> ring

theorem localQ0_deriv15 (m : ℝ) (x t : ℂ) :
    HasDerivAt (localQ015 m x) (2*t-(m:ℂ)*(x-1)) t := by
  have h := (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul ((m:ℂ)*(x-1)))).sub_const x
  convert h using 1 <;> simp [localQ015] <;> ring

-- Exact quadratic identity from the manuscript (not just an asymptotic).
theorem localQ0_identity15 (m : ℝ) (x t : ℂ) (hm : m+1 ≠ 0) :
    (t+(m:ℂ))/((m+1:ℝ):ℂ)*localP2D15 m x t +
      ((m-1:ℝ):ℂ)/((m+1:ℝ):ℂ)*localP215 m x t = localQ015 m x t := by
  have hn : ((m+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  unfold localP2D15 localP215 localQ015
  field_simp [hn]
  push_cast
  ring

theorem farCorrection_deriv15 {ι : Type*} [Fintype ι] (m : ℝ) (y : ι → ℂ) (t : ℂ)
    (hn : ∀ i,t+(m:ℂ)-((m+1:ℝ):ℂ)*y i ≠ 0) :
    HasDerivAt (farCorrection15 m y) (farCorrectionD15 m y t) t := by
  unfold farCorrection15 farCorrectionD15
  apply finset_hasDerivAt_sum14
  intro i _
  have h := (((hasDerivAt_id' t).add_const (m:ℂ)).sub_const (((m+1:ℝ):ℂ)*y i)).inv (hn i)
  convert h.const_mul (y i) using 1 <;> ring

-- Multiply the local equation by (t+m)/(m+1). The far set has exactly
-- m-1 entries; all terms in the remainder contain a far-root factor.
theorem local_two_equation15 {ι : Type*} [Fintype ι] (m : ℝ) (x t : ℂ) (y : ι → ℂ)
    (hm : m+1 ≠ 0) (hc : (Fintype.card ι:ℝ)=m-1)
    (hn : ∀ i,t+(m:ℂ)-((m+1:ℝ):ℂ)*y i ≠ 0) :
    (t+(m:ℂ))/((m+1:ℝ):ℂ)*(localP2D15 m x t+
      localP215 m x t*(∑ i,(t+(m:ℂ)-((m+1:ℝ):ℂ)*y i)⁻¹)) =
      localQ015 m x t+localP215 m x t*farCorrection15 m y t := by
  classical
  let N : ℂ := ((m+1:ℝ):ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have he (i : ι) : (t+(m:ℂ))/N*(t+(m:ℂ)-N*y i)⁻¹ =
      1/N+y i/(t+(m:ℂ)-N*y i) := by
    field_simp [hN,show t+(m:ℂ)-N*y i ≠ 0 from hn i] <;> ring
  have hs : (t+(m:ℂ))/N*(∑ i,(t+(m:ℂ)-N*y i)⁻¹) = ((m-1:ℝ):ℂ)/N+farCorrection15 m y t := by
    rw [Finset.mul_sum]
    simp_rw [he,Finset.sum_add_distrib]
    have hc' : (Fintype.card ι:ℂ)=((m-1:ℝ):ℂ) := by exact_mod_cast hc
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc']
    unfold farCorrection15
    dsimp [N]
    ring
  change (t+(m:ℂ))/N*(localP2D15 m x t+localP215 m x t*(∑ i,(t+(m:ℂ)-N*y i)⁻¹)) = _
  calc
    _ = (t+(m:ℂ))/N*localP2D15 m x t+localP215 m x t*((t+(m:ℂ))/N*(∑ i,(t+(m:ℂ)-N*y i)⁻¹)) := by ring
    _ = localQ015 m x t+localP215 m x t*farCorrection15 m y t := by
      rw [hs]
      have hh := localQ0_identity15 m x t hm
      change (t+(m:ℂ))/N*localP2D15 m x t+((m-1:ℝ):ℂ)/N*localP215 m x t=localQ015 m x t at hh
      linear_combination hh

-- Bounds for a far denominator when all the remaining roots have total
-- modulus T ≤ 1/4. They are uniform on the entire disk of radius R.
theorem macro_far_denominator15 (m R : ℝ) (t y : ℂ)
    (hm : 4*(R+1) ≤ m) (hR : 0 ≤ R) (ht : ‖t‖ ≤ R) (hy : ‖y‖ ≤ 1/4) :
    m/2 ≤ ‖t+(m:ℂ)-((m+1:ℝ):ℂ)*y‖ := by
  have hm0 : 0 ≤ m := by linarith
  have hN : 0 ≤ m+1 := by linarith
  have h1 := norm_sub_le (t+(m:ℂ)-((m+1:ℝ):ℂ)*y) (t-((m+1:ℝ):ℂ)*y)
  rw [show t+(m:ℂ)-((m+1:ℝ):ℂ)*y-(t-((m+1:ℝ):ℂ)*y)=(m:ℂ) by ring,Complex.norm_of_nonneg hm0] at h1
  have h2 := norm_sub_le t (((m+1:ℝ):ℂ)*y)
  rw [norm_mul,Complex.norm_of_nonneg hN] at h2
  have h3 := mul_le_mul_of_nonneg_left hy hN
  linarith only [h1,h2,h3,ht,hm]

theorem farCorrection_bounds15 {ι : Type*} [Fintype ι] (m R : ℝ) (y : ι → ℂ) (t : ℂ)
    (hm : 4*(R+1) ≤ m) (hR : 0 ≤ R) (ht : ‖t‖ ≤ R)
    (hT : (∑ i,‖y i‖) ≤ 1/4) :
    ‖farCorrection15 m y t‖ ≤ 2*(∑ i,‖y i‖)/m ∧
    ‖farCorrectionD15 m y t‖ ≤ 4*(∑ i,‖y i‖)/m^2 := by
  have hm0 : 0 < m := by linarith
  have hy (i : ι) : ‖y i‖ ≤ 1/4 := (Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)).trans hT
  have hden (i : ι) := macro_far_denominator15 m R t (y i) hm hR ht (hy i)
  constructor
  · unfold farCorrection15
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i,2*‖y i‖/m := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_div]
        calc
          _ ≤ ‖y i‖/(m/2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hden i)
          _=_ := by field_simp [hm0.ne'] <;> ring
      _=_ := by rw [← Finset.sum_div,← Finset.mul_sum]
  · unfold farCorrectionD15
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i,4*‖y i‖/m^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_div,norm_neg,norm_pow]
        calc
          _ ≤ ‖y i‖/(m/2)^2 := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) (hden i) _)
          _=_ := by field_simp [hm0.ne'] <;> ring
      _=_ := by rw [← Finset.sum_div,← Finset.mul_sum]

-- Fixed polynomial bound from m|x-1| ≤ L, including the derivative.
theorem localP2_bounds15 (m R L : ℝ) (x t : ℂ)
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hL : 0 ≤ L) (ht : ‖t‖ ≤ R)
    (hx : ‖(m:ℂ)*(x-1)‖ ≤ L) :
    ‖localP215 m x t‖ ≤ (R+1)*(R+1+2*L) ∧
    ‖localP2D15 m x t‖ ≤ 2*R+2+2*L := by
  have hm0 : 0 ≤ m := by linarith
  have hm1 : 0 ≤ m+1 := by linarith
  have hx' : m*‖x-1‖ ≤ L := by simpa only [norm_mul,Complex.norm_of_nonneg hm0] using hx
  have hb : ‖((m+1:ℝ):ℂ)*x-(m:ℂ)‖ ≤ 1+2*L := by
    rw [show ((m+1:ℝ):ℂ)*x-(m:ℂ)=1+((m+1:ℝ):ℂ)*(x-1) by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hm1]
    have h := mul_le_mul_of_nonneg_right (show m+1 ≤ 2*m by linarith) (norm_nonneg (x-1))
    linarith only [h,hx']
  have h1 : ‖t-1‖ ≤ R+1 := by
    have h := norm_sub_le t (1:ℂ)
    rw [norm_one] at h
    linarith only [h,ht]
  have h2 : ‖t-((m+1:ℝ):ℂ)*x+(m:ℂ)‖ ≤ R+1+2*L := by
    rw [show t-((m+1:ℝ):ℂ)*x+(m:ℂ)=t-(((m+1:ℝ):ℂ)*x-(m:ℂ)) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [ht,hb])
  constructor
  · unfold localP215
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  · unfold localP2D15
    exact (norm_add_le _ _).trans (by linarith only [h1,h2])

-- The actual O(T/m) function and derivative errors on a fixed disk.
-- In particular these bounds vanish identically when T=0.
theorem local_two_error_bounds15 {ι : Type*} [Fintype ι] (m R L : ℝ) (x t : ℂ) (y : ι → ℂ)
    (hm : 4*(R+1) ≤ m) (hR : 0 ≤ R) (hL : 0 ≤ L) (ht : ‖t‖ ≤ R)
    (hx : ‖(m:ℂ)*(x-1)‖ ≤ L) (hT : (∑ i,‖y i‖) ≤ 1/4) :
    let C := 4*((R+1)*(R+1+2*L)+2*R+2+2*L)
    let T := ∑ i,‖y i‖
    ‖localP215 m x t*farCorrection15 m y t‖ ≤ C*T/m ∧
    ‖localP2D15 m x t*farCorrection15 m y t+localP215 m x t*farCorrectionD15 m y t‖ ≤ C*T/m := by
  dsimp only
  let T : ℝ := ∑ i,‖y i‖
  let A := (R+1)*(R+1+2*L)
  let B := 2*R+2+2*L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  obtain ⟨hP,hD⟩ := localP2_bounds15 m R L x t hm1 hR hL ht hx
  obtain ⟨hU,hV⟩ := farCorrection_bounds15 m R y t hm hR ht hT
  change ‖localP215 m x t‖ ≤ A at hP
  change ‖localP2D15 m x t‖ ≤ B at hD
  change ‖farCorrection15 m y t‖ ≤ 2*T/m at hU
  change ‖farCorrectionD15 m y t‖ ≤ 4*T/m^2 at hV
  have hV' : ‖farCorrectionD15 m y t‖ ≤ 4*T/m := by
    apply hV.trans
    apply div_le_div_of_nonneg_left (by positivity) hm0
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm1) hm0.le]
  have h1 : ‖localP215 m x t*farCorrection15 m y t‖ ≤ A*(2*T/m) := by
    rw [norm_mul]
    exact mul_le_mul hP hU (norm_nonneg _) hA
  have h2 : ‖localP2D15 m x t*farCorrection15 m y t‖ ≤ B*(2*T/m) := by
    rw [norm_mul]
    exact mul_le_mul hD hU (norm_nonneg _) hB
  have h3 : ‖localP215 m x t*farCorrectionD15 m y t‖ ≤ A*(4*T/m) := by
    rw [norm_mul]
    exact mul_le_mul hP hV' (norm_nonneg _) hA
  have hAB : (R+1)*(R+1+2*L)+2*R+2+2*L = A+B := by dsimp [A,B]; ring
  rw [hAB]
  change ‖localP215 m x t*farCorrection15 m y t‖ ≤ 4*(A+B)*T/m ∧
    ‖localP2D15 m x t*farCorrection15 m y t+localP215 m x t*farCorrectionD15 m y t‖ ≤ 4*(A+B)*T/m
  constructor
  · apply h1.trans
    have hh := mul_le_mul_of_nonneg_right (show 2*A ≤ 4*(A+B) by linarith) (div_nonneg hT0 hm0.le)
    convert hh using 1 <;> ring
  · apply (norm_add_le _ _).trans
    apply (add_le_add h2 h3).trans
    have hh := mul_le_mul_of_nonneg_right (show 2*B+4*A ≤ 4*(A+B) by linarith) (div_nonneg hT0 hm0.le)
    convert hh using 1 <;> ring

-- Uniform approximation of each small-root far reciprocal by 1/(m+1).
theorem small_far_reciprocal15 (m R : ℝ) (y t : ℂ)
    (hm : 4*(R+1) ≤ m) (hR : 0 ≤ R) (ht : ‖t‖ ≤ R) (hy : ‖y‖ ≤ 1/2) :
    let N := m+1
    ‖(t+(m:ℂ)-((m+1:ℝ):ℂ)*y)⁻¹-(((m+1:ℝ):ℂ)⁻¹)‖ ≤ 4*(N*‖y‖+R+1)/N^2 ∧
    ‖(t+(m:ℂ)-((m+1:ℝ):ℂ)*y)^(-2:ℤ)‖ ≤ 16/N^2 := by
  dsimp only
  let N := m+1
  let D := t+(m:ℂ)-(N:ℂ)*y
  have hm0 : 0 ≤ m := by linarith
  have hN : 0 < N := by dsimp [N]; linarith
  have hD : N/4 ≤ ‖D‖ := by
    have h1 := norm_sub_le D (t-(N:ℂ)*y)
    rw [show D-(t-(N:ℂ)*y)=(m:ℂ) by dsimp [D]; ring,Complex.norm_of_nonneg hm0] at h1
    have h2 := norm_sub_le t ((N:ℂ)*y)
    rw [norm_mul,Complex.norm_of_nonneg hN.le] at h2
    have h3 := mul_le_mul_of_nonneg_left hy hN.le
    dsimp [N] at h1 h2 h3 ⊢
    linarith only [h1,h2,h3,hm,ht]
  have hDn : D ≠ 0 := norm_pos_iff.mp (by linarith only [hN,hD])
  have hNn : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hnum : ‖(N:ℂ)-D‖ ≤ N*‖y‖+R+1 := by
    rw [show (N:ℂ)-D=(N:ℂ)*y-t+1 by dsimp [D,N]; push_cast; ring]
    have h1 := norm_add_le ((N:ℂ)*y-t) (1:ℂ)
    have h2 := norm_sub_le ((N:ℂ)*y) t
    rw [norm_one] at h1
    rw [norm_mul,Complex.norm_of_nonneg hN.le] at h2
    linarith only [h1,h2,ht]
  change ‖D⁻¹-(N:ℂ)⁻¹‖ ≤ 4*(N*‖y‖+R+1)/N^2 ∧ ‖D^(-2:ℤ)‖ ≤ 16/N^2
  constructor
  · rw [show D⁻¹-(N:ℂ)⁻¹=((N:ℂ)-D)/(D*(N:ℂ)) by field_simp [hDn,hNn] <;> ring,norm_div,norm_mul,Complex.norm_of_nonneg hN.le]
    have hd := mul_le_mul_of_nonneg_right hD hN.le
    calc
      _ ≤ (N*‖y‖+R+1)/(‖D‖*N) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (N*‖y‖+R+1)/(N/4*N) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _=_ := by field_simp [hN.ne'] <;> ring
  · rw [show D^(-2:ℤ)=(D^2)⁻¹ by simp <;> rfl,norm_inv,norm_pow,← one_div]
    calc
      _ ≤ 1/(N/4)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hD _)
      _=_ := by field_simp [hN.ne'] <;> ring

/-! The finite polynomial/permanent identity.  We use factorial moments of
coefficients rather than integration on the positive real axis. -/

-- Number of permutations fixing all members of s, including multiplicity
-- of arbitrary permutations on the complement.
theorem perm_fix_count15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) :
    (Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i ∈ s, σ i=i)).card =
      (Fintype.card {i : ι // i∉s}).factorial := by
  classical
  let p : ι → Prop := fun i => i∉s
  let f : Equiv.Perm {i : ι // p i} → Equiv.Perm ι := Equiv.Perm.ofSubtype
  have hf : Function.Injective f := Equiv.Perm.ofSubtype_injective
  have him : Finset.univ.image f = Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i∈s,σ i=i) := by
    ext σ
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨τ,rfl⟩ i hi
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa [p] using hi)
    · intro h
      have hp (i : ι) : p (σ i) ↔ p i := by
        change σ i∉s ↔ i∉s
        constructor
        · intro hi hs
          exact hi (by simpa [h i hs] using hs)
        · intro hi hs
          have hfix := h (σ i) hs
          have he : σ i=i := σ.injective hfix
          exact hi (he ▸ hs)
      exact ⟨σ.subtypePerm hp,Equiv.Perm.ofSubtype_subtypePerm hp (fun i hi hs => hi (h i hs))⟩
  rw [← him,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_perm]

-- Expanding each matrix entry as 1 + a diagonal correction avoids the
-- use of derangement numbers altogether.
theorem permanent_subset_expansion15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℂ) : permanent15 (diagPlusOnes15 q) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        (∏ i∈s,(q i-1))*((Fintype.card {i : ι // i∉s}).factorial:ℂ) := by
  classical
  unfold permanent15
  have he (σ : Equiv.Perm ι) (i : ι) : diagPlusOnes15 q i (σ i) =
      (if σ i=i then q i-1 else 0)+1 := by
    by_cases hi : σ i=i <;> simp [diagPlusOnes15,hi]
  simp_rw [he,Finset.prod_add,Finset.prod_const_one,mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hs (σ : Equiv.Perm ι) : (∏ i∈s, if σ i=i then q i-1 else 0) =
      if ∀ i∈s,σ i=i then (∏ i∈s,(q i-1)) else 0 := by
    by_cases h : ∀ i∈s,σ i=i
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_pos (h i hi)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i,hi,hne⟩ := h
      exact Finset.prod_eq_zero hi (if_neg hne)
  simp_rw [hs,← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,perm_fix_count15]
  ring

-- The complement cardinal is exactly the number of unchosen indices.
theorem compl_card15 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Fintype.card {i : ι // i∉s} = ((Finset.univ : Finset ι) \ s).card := by
  classical
  let e : {i : ι // i∉s} ≃ {i : ι // i∈((Finset.univ : Finset ι) \ s)} :=
    {toFun := fun i => ⟨i.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,i.2⟩⟩
     invFun := fun i => ⟨i.1,(Finset.mem_sdiff.mp i.2).2⟩
     left_inv := fun i => rfl
     right_inv := fun i => rfl}
  rw [Fintype.card_congr e]
  first | exact Fintype.card_coe _ | exact? | simp only [Fintype.card_coe]

def factorialMoment15 (N : ℕ) (P : Polynomial ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), (j.factorial:ℂ)*P.coeff j

theorem factorialMoment_sum15 {ι : Type*} (s : Finset ι) (N : ℕ)
    (P : ι → Polynomial ℂ) : factorialMoment15 N (∑ i∈s,P i)=
      ∑ i∈s,factorialMoment15 N (P i) := by
  unfold factorialMoment15
  have hc (j : ℕ) : (∑ i ∈ s, P i).coeff j = ∑ i ∈ s, (P i).coeff j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi,Polynomial.coeff_add,ih]
  simp_rw [hc,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem factorialMoment_monomial15 (N j : ℕ) (c : ℂ) (hj : j ≤ N) :
    factorialMoment15 N (C c*X^j) = (j.factorial:ℂ)*c := by
  classical
  unfold factorialMoment15
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.coeff_C_mul]
  · intro i _ hi
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hi,Ne.symm hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

-- Moment of P-P' telescopes to its constant coefficient whenever the
-- cutoff contains its degree.  The factorials are exactly what cancels.
theorem factorialMoment_sub_derivative15 (N : ℕ) (P : Polynomial ℂ)
    (hN : P.natDegree ≤ N) : factorialMoment15 N (P-P.derivative)=P.eval 0 := by
  unfold factorialMoment15
  simp only [Polynomial.coeff_sub,Polynomial.coeff_derivative,mul_sub,Finset.sum_sub_distrib]
  have hs (j : ℕ) : (j.factorial:ℂ)*(P.coeff (j+1)*((j:ℂ)+1)) =
      ((j+1).factorial:ℂ)*P.coeff (j+1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  simp_rw [hs]
  have htop : P.coeff (N+1)=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let F : ℕ → ℂ := fun j => (j.factorial:ℂ)*P.coeff j
  change (∑ j ∈ Finset.range (N+1),F j)-(∑ j ∈ Finset.range (N+1),F (j+1)) = P.eval 0
  have h1 := Finset.sum_range_succ' F N
  have h2 := Finset.sum_range_succ (fun j => F (j+1)) N
  rw [h1,h2]
  have hz : F (N+1)=0 := by simp [F,htop]
  have h0 : F 0=P.eval 0 := by
    simp only [F,Nat.factorial_zero,Nat.cast_one,one_mul] <;>
      first | exact Polynomial.coeff_zero_eq_eval_zero P | exact (Polynomial.eval_zero P).symm | exact?
  rw [hz,h0]
  ring

-- A fixed finite product of linear factors in the variable s.
theorem permanent_factorialMoment15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℂ) : permanent15 (diagPlusOnes15 q)=
      factorialMoment15 (Fintype.card ι) (∏ i, (C (q i-1)+X)) := by
  classical
  rw [permanent_subset_expansion15,Finset.prod_add,factorialMoment_sum15]
  apply Finset.sum_congr rfl
  intro s _
  rw [compl_card15]
  rw [← map_prod,Finset.prod_const]
  rw [factorialMoment_monomial15]
  · ring
  · simpa using Finset.card_le_card (Finset.sdiff_subset : ((Finset.univ : Finset ι) \ s) ⊆ Finset.univ)

-- Monic complex polynomials factor into a labelled tuple.  Reuse the
-- multiset-enumeration lemma from Step4.
theorem monic_factor15 (P : Polynomial ℂ) (hP : P.Monic) (d : ℕ)
    (hd : P.natDegree=d) : ∃ q : Fin d → ℂ, P=∏ i,(X-C (q i)) := by
  classical
  have hs : P.Splits (RingHom.id ℂ) := by first | exact IsAlgClosed.splits P | exact IsAlgClosed.splits _ _ | exact?
  have hc : P.roots.card=d := by
    rw [← hd]
    first | exact hs.natDegree_eq_card_roots.symm | exact (hs.natDegree_eq_card_roots hP.ne_zero).symm | exact (Polynomial.natDegree_eq_card_roots hs).symm | exact?
  have hf : P=(P.roots.map (fun q => X-C q)).prod := by
    first | exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP (hc.trans hd.symm)).symm
          | simpa [hP.leadingCoeff] using hs.eq_prod_roots
          | exact?
  -- This is precisely the general multiset-enumeration lemma used in Step4.
  have hq : ∃ q : Fin d → ℂ, (P.roots.map (fun q => X-C q)).prod=∏ i,(X-C (q i)) := by
    rw [← hc]
    exact enumerate_multiset_product P.roots
  obtain ⟨q,hq⟩ := hq
  exact ⟨q,hf.trans hq⟩

-- Inverse of 1+∂ at t=1, expressed in the reflected variable 1-s.
theorem local_permanent_zero15 (d : ℕ) (P : Polynomial ℂ) (q : Fin d → ℂ)
    (hd : P.natDegree=d) (hP : P.eval 1=0)
    (hq : P+P.derivative=∏ i,(X-C (q i))) : permanent15 (diagPlusOnes15 q)=0 := by
  classical
  let A : Polynomial ℂ := C 1-X
  let B := P.comp A
  have hA : A.derivative= -1 := by simp [A,Polynomial.derivative_sub]
  have hB : B.natDegree ≤ d := by
    calc
      _ ≤ P.natDegree*A.natDegree := Polynomial.natDegree_comp_le
      _ = d := by
        have hdeg : A.natDegree = 1 := by
          dsimp [A]
          have hle : (C (1:ℂ)-X).natDegree ≤ 1 := by
            apply (Polynomial.natDegree_sub_le _ _).trans
            simp
          have hc : (C (1:ℂ)-X).coeff 1 = -1 := by
            simp only [Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_X] <;> norm_num
          exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
        rw [hd,hdeg,mul_one]
  have he : (P+P.derivative).comp A = B-B.derivative := by
    simp only [B,Polynomial.add_comp,Polynomial.derivative_comp,hA]
    ring
  have hF : (∏ i : Fin d,(C (q i-1)+X)) = C ((-1:ℂ)^d)*(B-B.derivative) := by
    rw [← he,hq,Polynomial.prod_comp]
    have hlin (i : Fin d) : (C (q i-1)+X:Polynomial ℂ)=(-1)*(X-C (q i)).comp A := by
      simp only [A,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,map_sub]
      simp only [map_one]
      ring
    simp_rw [hlin,Finset.prod_mul_distrib]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    congr 1
    rw [map_pow]
    simp
  rw [permanent_factorialMoment15,Fintype.card_fin,hF]
  unfold factorialMoment15
  simp only [Polynomial.coeff_C_mul]
  have hM : factorialMoment15 d (B-B.derivative)=0 := by
    rw [factorialMoment_sub_derivative15 d B hB]
    simpa [B,A,Polynomial.eval_comp] using hP
  change (∑ j ∈ Finset.range (d+1), (j.factorial:ℂ)*((-1:ℂ)^d*(B-B.derivative).coeff j))=0
  calc
    _ = (-1:ℂ)^d*factorialMoment15 d (B-B.derivative) := by
      unfold factorialMoment15
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    _ = 0 := by rw [hM,mul_zero]

-- Strict part of the limiting local-polynomial lemma.
theorem local_permanent_root15 (d : ℕ) (P : Polynomial ℂ) (q : Fin d → ℂ)
    (hd : 3 ≤ d) (hdeg : P.natDegree=d) (hP : P.eval 1=0)
    (hq : P+P.derivative=∏ i,(X-C (q i))) :
    ∃ i, ‖q i‖ < (d:ℝ)-1 := by
  by_contra! hn
  exact permanent_diagPlusOnes_nonzero15 d hd q hn (local_permanent_zero15 d P q hdeg hP hq)


/-! Macro normalization and finite selection of local roots. -/
namespace Counterexample12

def macroY15 (d : Counterexample12) (i : Fin d.m) : ℂ :=
  (d.k:ℂ)*d.y i/((d.m:ℂ)+1)
def macroB15 (d : Counterexample12) (i : Fin d.m) : ℂ :=
  (d.k:ℂ)*d.y i-(d.m:ℂ)
def macroW15 (d : Counterexample12) (i : Fin d.m) : ℂ :=
  (d.k:ℂ)*d.w i-(d.m:ℂ)

theorem macroY_budget15 (d : Counterexample12) : ∑ i,‖d.macroY15 i‖=d.k := by
  unfold macroY15
  simp_rw [norm_div,norm_mul,Complex.norm_of_nonneg d.kpos.le]
  rw [show ‖(d.m:ℂ)+1‖=(d.m:ℝ)+1 by simpa using degree_norm d.m 1]
  rw [← Finset.sum_div,← Finset.mul_sum,d.root_budget15]
  field_simp

theorem macroB_identity15 (d : Counterexample12) (i : Fin d.m) :
    d.macroB15 i=((d.m:ℂ)+1)*d.macroY15 i-(d.m:ℂ) := by
  unfold macroB15 macroY15
  field_simp [degree_complex_ne_zero d.m] <;> ring

theorem macroY_identity15 (d : Counterexample12) (i : Fin d.m) :
    d.macroY15 i=1+(d.macroB15 i-1)/((d.m:ℂ)+1) := by
  rw [d.macroB_identity15]
  field_simp [degree_complex_ne_zero d.m] <;> ring

theorem macro_target15 (d : Counterexample12) : (d.k:ℂ)*(d.a:ℂ)-(d.m:ℂ)=1 := by
  have h := d.k_h
  have ha := d.centre_identity15
  have he : d.k*d.a=(d.m:ℝ)+1 := by
    apply (mul_right_cancel₀ d.mRpos.ne')
    calc
      d.k*d.a*(d.m:ℝ)=d.k*(((d.m:ℝ)+1)*d.h) := by rw [ha]; ring
      _=((d.m:ℝ)+1)*(d.m:ℝ) := by rw [← d.k_h]; ring
  exact_mod_cast (show d.k*d.a-(d.m:ℝ)=1 by linarith only [he])

theorem macro_excluded15 (d : Counterexample12) (j : Fin d.m) : d.k < ‖d.macroW15 j‖ := by
  have he : (d.k:ℂ)*(d.h:ℂ)=(d.m:ℂ) := by exact_mod_cast d.k_h
  unfold macroW15
  rw [← he,← mul_sub,norm_mul,Complex.norm_of_nonneg d.kpos.le,norm_sub_rev]
  simpa using mul_lt_mul_of_pos_left (d.excluded j) d.kpos

-- The affine transformation of the derivative is an exact polynomial
-- factorization, including multiplicities (not merely a root-set identity).
theorem macro_factor15 (d : Counterexample12) :
    (targetPolynomial 1 d.macroB15).derivative = C ((d.m:ℂ)+1)*(∏ j,(X-C (d.macroW15 j))) := by
  let s : ℂ := (d.k:ℂ)
  let t : ℂ := -(d.m:ℂ)
  let A := affinePolynomial s t
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr d.kpos.ne'
  have ht : affinePoint s t (d.a:ℂ)=1 := by simpa [s,t,affinePoint,sub_eq_add_neg] using d.macro_target15
  have hy : (fun i => affinePoint s t (d.y i))=d.macroB15 := by funext i; simp [s,t,affinePoint,macroB15,sub_eq_add_neg]
  have hw : ∀ j, affinePoint s t (d.w j)=d.macroW15 j := by intro j; simp [s,t,affinePoint,macroW15,sub_eq_add_neg]
  have hh := congrArg Polynomial.derivative (target_comp_affine (d.a:ℂ) d.y s t)
  rw [ht,hy,Polynomial.derivative_comp,affine_derivative,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add] at hh
  rw [mul_comm (C s)] at hh
  change ((targetPolynomial 1 d.macroB15).derivative.comp A)*C s = C (s^(d.m+1))*(targetPolynomial (d.a:ℂ) d.y).derivative at hh
  have hf := d.factor
  unfold CriticalFactorization at hf
  rw [hf] at hh
  let Q : Polynomial ℂ := C ((d.m:ℂ)+1)*(∏ j,(X-C (d.macroW15 j)))
  have hQ : Q.comp A=C (s^d.m)*(C ((d.m:ℂ)+1)*(∏ j,(X-C (d.w j)))) := by
    unfold Q
    rw [Polynomial.mul_comp,Polynomial.C_comp,Polynomial.prod_comp]
    have hfac (j : Fin d.m) : (X-C (d.macroW15 j)).comp A=C s*(X-C (d.w j)) := by
      rw [← hw j]
      exact affine_factor_comp s t (d.w j)
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← map_pow]
    ring
  have he : Q.comp A*C s = C (s^(d.m+1))*(C ((d.m:ℂ)+1)*(∏ j,(X-C (d.w j)))) := by rw [hQ,pow_succ,map_mul]; ring
  have hcomp : (targetPolynomial 1 d.macroB15).derivative.comp A=Q.comp A :=
    mul_right_cancel₀ (by exact Polynomial.C_ne_zero.mpr hs) (hh.trans he.symm)
  have hinv : A.comp (affinePolynomial s⁻¹ (-s⁻¹*t))=X := by
    simp only [A,affinePolynomial,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,map_neg,map_mul]
    have hsi : C s*C s⁻¹=(1:Polynomial ℂ) := by rw [← map_mul,mul_inv_cancel₀ hs,map_one]
    calc
      _ = (C s*C s⁻¹)*X - (C s*C s⁻¹)*C t+C t := by ring
      _ = X := by rw [hsi]; ring
  have h := congrArg (fun p : Polynomial ℂ => p.comp (affinePolynomial s⁻¹ (-s⁻¹*t))) hcomp
  simp only [Polynomial.comp_assoc,hinv,Polynomial.comp_X] at h
  exact h
end Counterexample12

-- Splitting a finite sum or product into the image of an embedding and
-- its complement.  These identities count roots with multiplicities.
def embeddingImage15 {ι κ : Type*} [Fintype ι] [DecidableEq κ] (e : ι ↪ κ) : Finset κ :=
  Finset.univ.map e

theorem embeddingImage_mem15 {ι κ : Type*} [Fintype ι] [DecidableEq κ] (e : ι ↪ κ) (j : κ) :
    j∈embeddingImage15 e ↔ ∃ i,e i=j := by simp [embeddingImage15]

theorem sum_embedding_split15 {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [AddCommMonoid R]
    (e : ι ↪ κ) (f : κ → R) :
    (∑ j,f j)=(∑ i,f (e i)) + ∑ j : {j : κ // j∉embeddingImage15 e},f j := by
  classical
  let s := embeddingImage15 e
  have h1 : (∑ j∈s,f j)=∑ i,f (e i) := by simp [s,embeddingImage15]
  have h2 : (∑ j∈Finset.univ\s,f j)=∑ j : {j : κ // j∉embeddingImage15 e},f j := by
    apply Finset.sum_subtype
    intro j; simp [s]
  rw [← h1,← h2]
  exact (Finset.sum_add_sum_compl s f).symm

theorem prod_embedding_split15 {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommMonoid R]
    (e : ι ↪ κ) (f : κ → R) :
    (∏ j,f j)=(∏ i,f (e i)) * ∏ j : {j : κ // j∉embeddingImage15 e},f j := by
  classical
  let s := embeddingImage15 e
  have h1 : (∏ j∈s,f j)=∏ i,f (e i) := by simp [s,embeddingImage15]
  have h2 : (∏ j∈Finset.univ\s,f j)=∏ j : {j : κ // j∉embeddingImage15 e},f j := by
    apply Finset.prod_subtype
    intro j; simp [s]
  rw [← h1,← h2]
  exact (Finset.prod_mul_prod_compl s f).symm

theorem card_embedding_compl15 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) : Fintype.card {j : κ // j∉embeddingImage15 e}+Fintype.card ι=Fintype.card κ := by
  classical
  rw [compl_card15,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,embeddingImage15,Finset.card_map,Finset.card_univ]
  have h := Fintype.card_le_of_injective e e.injective
  omega

theorem extend_embedding15 {κ : Type*} {l : ℕ} (e : Fin l ↪ κ) (j : κ)
    (hj : ∀ i,e i ≠ j) : ∃ f : Fin (l+1) ↪ κ, (∀ i,f i.castSucc=e i) ∧ f (Fin.last l)=j := by
  let f : Fin (l+1) → κ := Fin.lastCases j e
  have hf : Function.Injective f := by
    intro i k hik
    revert hik
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _; rfl
      · intro h; have h' : j=e k := by simpa [f] using h
        exact (hj k h'.symm).elim
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · intro h; have h' : e i=j := by simpa [f] using h
        exact (hj i h').elim
      · intro h; have h' : e i=e k := by simpa [f] using h
        rw [e.injective h']
  exact ⟨⟨f,hf⟩,fun i => by simp [f],by simp [f]⟩

-- Finite sums and products of convergent complex/real sequences.
private theorem finite_sum_limit15 {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0:α)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem finite_prod_limit15 {ι α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (1:α)))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- Selected roots must tend to 1 in the unshifted a=1 coordinates.
theorem macro_selected_Y_limit15 (d : ℕ → Counterexample12) (j : ∀ n,Fin (d n).m)
    (b : ℂ) (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hb : Tendsto (fun n => (d n).macroB15 (j n)) atTop (𝓝 b)) :
    Tendsto (fun n => (d n).macroY15 (j n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n => ((d n).m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop.comp hm)
  have hi : Tendsto (fun n => (((d n).m:ℂ)+1)⁻¹) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hn)
    change Tendsto (fun n => (((((d n).m:ℝ)+1)⁻¹:ℝ):ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) at h
    simpa only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero] using h
  have h := (tendsto_const_nhds (x:=(1:ℂ))).add ((hb.sub_const 1).mul hi)
  simp only [mul_zero,add_zero] at h
  simpa only [Counterexample12.macroY_identity15,div_eq_mul_inv] using h

-- Existence of l local roots along some common subsequence, with each
-- label converging.  No assertion about the remaining roots yet.
def LocalSelection15 (d : ℕ → Counterexample12) (l : ℕ) : Prop :=
  ∃ (φ : ℕ → ℕ), StrictMono φ ∧
    ∃ (e : ∀ n,Fin l ↪ Fin (d (φ n)).m) (b : Fin l → ℂ),
      ∀ i,Tendsto (fun n => (d (φ n)).macroB15 (e n i)) atTop (𝓝 (b i))

theorem localSelection_zero15 (d : ℕ → Counterexample12) : LocalSelection15 d 0 := by
  refine ⟨id,strictMono_id,fun n => ⟨Fin.elim0,fun i => Fin.elim0 i⟩,Fin.elim0,?_⟩
  intro i; exact Fin.elim0 i

theorem localSelection_bound15 (d : ℕ → Counterexample12) (K : ℝ) (l : ℕ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K)) (hs : LocalSelection15 d l) : (l:ℝ) ≤ K := by
  obtain ⟨φ,hφ,e,b,hb⟩ := hs
  have hy (i : Fin l) := macro_selected_Y_limit15 (d ∘ φ) (fun n => e n i) (b i) (hm.comp hφ.tendsto_atTop) (hb i)
  have hnorm (i : Fin l) : Tendsto (fun n => ‖(d (φ n)).macroY15 (e n i)‖) atTop (𝓝 1) := by simpa using (hy i).norm
  have hsum : Tendsto (fun n => ∑ i,‖(d (φ n)).macroY15 (e n i)‖) atTop (𝓝 (l:ℝ)) := by
    have h := finite_sum_limit15 (f := fun i n => ‖(d (φ n)).macroY15 (e n i)‖) (g := fun _ => (1:ℝ)) Finset.univ (fun i _ => hnorm i)
    simpa using h
  apply le_of_tendsto_of_tendsto hsum (hk.comp hφ.tendsto_atTop)
  apply Eventually.of_forall
  intro n
  have he := sum_embedding_split15 (e n) (fun j => ‖(d (φ n)).macroY15 j‖)
  rw [(d (φ n)).macroY_budget15] at he
  have h0 : 0 ≤ ∑ j : {j : Fin (d (φ n)).m // j∉embeddingImage15 (e n)}, ‖(d (φ n)).macroY15 j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change (∑ i, ‖(d (φ n)).macroY15 (e n i)‖) ≤ (d (φ n)).k
  linarith only [he,h0]

-- If far roots fail to escape uniformly, choose an additional local root
-- on a subsequence; the previous labels remain convergent.
theorem localSelection_extend15 (d : ℕ → Counterexample12) (l : ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (e : ∀ n,Fin l ↪ Fin (d (φ n)).m) (b : Fin l → ℂ)
    (hb : ∀ i,Tendsto (fun n => (d (φ n)).macroB15 (e n i)) atTop (𝓝 (b i)))
    (R : ℝ) (hf : ∃ᶠ n in atTop, ∃ j : Fin (d (φ n)).m,
      j∉embeddingImage15 (e n) ∧ ‖(d (φ n)).macroB15 j‖ ≤ R) : LocalSelection15 d (l+1) := by
  classical
  obtain ⟨ψ,hψ,hsel⟩ := extraction_of_frequently_atTop hf
  choose j hj hjR using hsel
  have hf' : ∃ᶠ n in atTop, (d (φ (ψ n))).macroB15 (j n)∈Metric.closedBall (0:ℂ) R :=
    (Eventually.of_forall (fun n => by simpa [Metric.mem_closedBall,dist_zero_right] using hjR n)).frequently
  obtain ⟨z,_,χ,hχ,hz⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hf'
  have hex (n : ℕ) := extend_embedding15 (e (ψ (χ n))) (j (χ n))
    (fun i hi => hj (χ n) ((embeddingImage_mem15 _ _).2 ⟨i,hi⟩))
  choose f hf hlast using hex
  refine ⟨φ ∘ ψ ∘ χ,hφ.comp (hψ.comp hχ),f,Fin.lastCases z b,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [Fin.lastCases_last,hlast,Function.comp_apply] using hz
  · simpa only [Fin.lastCases_castSucc,hf,Function.comp_apply] using (hb i).comp (hψ.comp hχ).tendsto_atTop

-- Maximal number of selected roots: the budget bounds it by K, and
-- failure of uniform escape would strictly increase that number.
theorem macro_extract15 (d : ℕ → Counterexample12) (K : ℝ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K)) :
    ∃ (l : ℕ) (φ : ℕ → ℕ), (l:ℝ) ≤ K ∧ StrictMono φ ∧
      ∃ (e : ∀ n,Fin l ↪ Fin (d (φ n)).m) (b : Fin l → ℂ),
        (∀ i,Tendsto (fun n => (d (φ n)).macroB15 (e n i)) atTop (𝓝 (b i))) ∧
        (∀ R : ℝ,∀ᶠ n in atTop,∀ j : Fin (d (φ n)).m,
          j∉embeddingImage15 (e n) → R < ‖(d (φ n)).macroB15 j‖) := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt K
  let s := (Finset.range (L+1)).filter (LocalSelection15 d)
  have hs : s.Nonempty := ⟨0,by simp [s,localSelection_zero15]⟩
  let l := s.max' hs
  have hl := Finset.max'_mem s hs
  change l∈s at hl
  have hsel : LocalSelection15 d l := (Finset.mem_filter.mp hl).2
  have hbound := localSelection_bound15 d K l hm hk hsel
  obtain ⟨φ,hφ,e,b,hb⟩ := hsel
  refine ⟨l,φ,hbound,hφ,e,b,hb,?_⟩
  intro R
  by_contra hbad
  have hf : ∃ᶠ n in atTop, ∃ j : Fin (d (φ n)).m,
      j∉embeddingImage15 (e n) ∧ ‖(d (φ n)).macroB15 j‖ ≤ R := by
    simp only [Filter.not_eventually,not_forall,Classical.not_imp,not_lt] at hbad
    exact hbad.mono (fun n hn => by
      obtain ⟨j,hj,hjn⟩ := hn
      exact ⟨j,hj,hjn⟩)
  have hplus := localSelection_extend15 d l φ hφ e b hb R hf
  have hplusK := localSelection_bound15 d K (l+1) hm hk hplus
  have hplusL : l+1 < L+1 := by
    have h : ((l+1:ℕ):ℝ) < (L:ℝ) := hplusK.trans_lt hL
    have h' : l+1 < L := by exact_mod_cast h
    omega
  have hmem : l+1∈s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hplusL,hplus⟩
  have hle : l+1 ≤ l := Finset.le_max' s _ hmem
  omega


/-! Uniform reciprocal estimates for the escaping roots.  The following
bound uses the total modulus budget directly and does not split the far
roots into small and large roots. -/

def resolventD15 {ι : Type*} [Fintype ι] (z : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i, -((t-z i)⁻¹)^2

theorem resolvent_deriv15 {ι : Type*} [Fintype ι] (z : ι → ℂ) (t : ℂ)
    (h : ∀ i,t-z i ≠ 0) : HasDerivAt (resolvent15 z) (resolventD15 z t) t := by
  classical
  unfold resolvent15 resolventD15
  apply finset_hasDerivAt_sum14
  intro i _
  have hh := ((hasDerivAt_id' t).sub_const (z i)).inv (h i)
  convert hh using 1 <;> simp [div_eq_mul_inv,inv_pow]

theorem far_resolvent_uniform15 {ι : Type*} [Fintype ι] (m l C R D : ℝ)
    (y b : ι → ℂ) (t : ℂ) (hm : 0 ≤ m) (hl : 0 ≤ l) (hC : 0 ≤ C) (hR : 0 ≤ R) (hD : 1 ≤ D)
    (hc : (Fintype.card ι:ℝ)+l=m) (hy : ∑ i,‖y i‖ ≤ C)
    (hb : ∀ i,b i=((m+1:ℝ):ℂ)*y i-(m:ℂ)) (ht : ‖t‖ ≤ R)
    (hfar : ∀ i,D ≤ ‖t-b i‖) :
    ‖resolvent15 b t-1‖ ≤ (C+R+1)/D+(l+1)/(m+1) ∧
    ‖resolventD15 b t‖ ≤ (C+R+2)/D := by
  let N : ℝ := m+1
  have hN : 0 < N := by dsimp [N]; linarith
  have hD0 : 0 < D := by linarith
  have hNc : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hn (i : ι) : t-b i ≠ 0 := norm_pos_iff.mp (hD0.trans_le (hfar i))
  have hcount : (Fintype.card ι:ℝ) ≤ N := by dsimp [N]; linarith
  have hbound (i : ι) : ‖(t-b i)⁻¹-(N:ℂ)⁻¹‖ ≤ (‖y i‖+(R+1)/N)/D := by
    have he : (t-b i)⁻¹-(N:ℂ)⁻¹ = (y i+(1-t)/(N:ℂ))/(t-b i) := by
      have hbi := hb i
      change b i=(N:ℂ)*y i-(m:ℂ) at hbi
      field_simp [hn i,hNc]
      push_cast [N] at hbi ⊢
      linear_combination hbi
    rw [he,norm_div]
    have hnum := norm_add_le (y i) ((1-t)/(N:ℂ))
    rw [norm_div,Complex.norm_of_nonneg hN.le] at hnum
    have hnum' := norm_sub_le (1:ℂ) t
    rw [norm_one] at hnum'
    have hnum'' : ‖y i+(1-t)/(N:ℂ)‖ ≤ ‖y i‖+(R+1)/N := by
      have h := div_le_div_of_nonneg_right (show ‖1-t‖ ≤ R+1 by linarith only [hnum',ht]) hN.le
      linarith only [h,hnum]
    exact (div_le_div_of_nonneg_right hnum'' (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hD0 (hfar i))
  have hsum : ∑ i,‖(t-b i)⁻¹-(N:ℂ)⁻¹‖ ≤ (C+R+1)/D := by
    calc
      _ ≤ ∑ i,(‖y i‖+(R+1)/N)/D := Finset.sum_le_sum (fun i _ => hbound i)
      _ ≤ _ := by
        rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        apply div_le_div_of_nonneg_right _ hD0.le
        have hh : (Fintype.card ι:ℝ)*((R+1)/N) ≤ R+1 := by
          calc
            _ ≤ N*((R+1)/N) := mul_le_mul_of_nonneg_right hcount (by positivity)
            _=_ := by field_simp [hN.ne']
        linarith only [hh,hy]
  have hsumC : ‖resolvent15 b t-(Fintype.card ι:ℂ)*(N:ℂ)⁻¹‖ ≤ (C+R+1)/D := by
    unfold resolvent15
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans hsum
  have hconst : ‖(Fintype.card ι:ℂ)*(N:ℂ)⁻¹-1‖=(l+1)/N := by
    have he : (Fintype.card ι:ℂ)*(N:ℂ)⁻¹-1= -(((l+1)/N:ℝ):ℂ) := by
      have hc' : (Fintype.card ι:ℂ)+(l:ℂ)=(m:ℂ) := by exact_mod_cast hc
      push_cast
      field_simp [hNc]
      have hN' : (N:ℂ)=(m:ℂ)+1 := by simp [N]
      linear_combination hc' - hN'
    rw [he,norm_neg,Complex.norm_of_nonneg (by positivity)]
  constructor
  · have h := norm_add_le (resolvent15 b t-(Fintype.card ι:ℂ)*(N:ℂ)⁻¹) ((Fintype.card ι:ℂ)*(N:ℂ)⁻¹-1)
    rw [show resolvent15 b t-(Fintype.card ι:ℂ)*(N:ℂ)⁻¹+((Fintype.card ι:ℂ)*(N:ℂ)⁻¹-1)=resolvent15 b t-1 by ring,hconst] at h
    linarith only [h,hsumC]
  · have hi (i : ι) : ‖(t-b i)⁻¹‖ ≤ 1/D := by
      rw [norm_inv,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hD0 (hfar i)
    have hsumI : ∑ i,‖(t-b i)⁻¹‖ ≤ 1+(C+R+1)/D := by
      calc
        _ ≤ ∑ i,(‖(t-b i)⁻¹-(N:ℂ)⁻¹‖+‖(N:ℂ)⁻¹‖) := by
          apply Finset.sum_le_sum
          intro i _
          simpa using norm_add_le ((t-b i)⁻¹-(N:ℂ)⁻¹) ((N:ℂ)⁻¹)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,norm_inv,Complex.norm_of_nonneg hN.le]
          have h := mul_le_mul_of_nonneg_right hcount (inv_nonneg.mpr hN.le)
          rw [mul_inv_cancel₀ hN.ne'] at h
          linarith only [h,hsum]
    unfold resolventD15
    calc
      _ ≤ ∑ i,‖-((t-b i)⁻¹)^2‖ := norm_sum_le _ _
      _ ≤ ∑ i,‖(t-b i)⁻¹‖/D := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_neg,norm_pow,pow_two]
        calc
          _ ≤ ‖(t-b i)⁻¹‖*(1/D) := mul_le_mul_of_nonneg_left (hi i) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hD0.le
        have h := div_le_self (show 0 ≤ C+R+1 by positivity) hD
        linarith only [h,hsumI]

-- A maximal local selection carries no bounded far roots.  This estimate
-- applies on every compact disk, even when its center is not zero.
theorem macro_far_limits15 (d : ℕ → Counterexample12) (l : ℕ)
    (e : ∀ n,Fin l ↪ Fin (d n).m) (K R : ℝ) (hR : 0 ≤ R)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K))
    (hes : ∀ R : ℝ,∀ᶠ n in atTop,∀ j : Fin (d n).m,
      j∉embeddingImage15 (e n) → R < ‖(d n).macroB15 j‖) :
    ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,∀ t : ℂ,‖t‖ ≤ R →
      (∀ j : {j : Fin (d n).m // j∉embeddingImage15 (e n)},t-(d n).macroB15 j ≠ 0) ∧
      ‖resolvent15 (fun j : {j : Fin (d n).m // j∉embeddingImage15 (e n)} => (d n).macroB15 j) t-1‖ ≤ ε ∧
      ‖resolventD15 (fun j : {j : Fin (d n).m // j∉embeddingImage15 (e n)} => (d n).macroB15 j) t‖ ≤ ε := by
  intro ε hε
  let C := |K|+1
  let D := max 1 (2*(C+R+2)/ε)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hsmall : (C+R+2)/D ≤ ε/2 := by
    apply (div_le_iff₀ hD0).2
    have h := (div_le_iff₀ hε).1 (le_max_right 1 (2*(C+R+2)/ε))
    change 2*(C+R+2) ≤ D*ε at h
    linarith only [h]
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hK : K < C := by dsimp [C]; linarith only [le_abs_self K]
  filter_upwards [hes (D+R), hk.eventually (eventually_lt_nhds hK),
    hmR.eventually (eventually_ge_atTop (2*((l:ℝ)+1)/ε))] with n hn hkn hmn
  intro t ht
  let z := d n
  let I := {j : Fin z.m // j∉embeddingImage15 (e n)}
  have hc : (Fintype.card I:ℝ)+(l:ℝ)=(z.m:ℝ) := by
    have h := card_embedding_compl15 (e n)
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hy : ∑ j : I,‖z.macroY15 j‖ ≤ C := by
    have h := sum_embedding_split15 (e n) (fun j => ‖z.macroY15 j‖)
    change (∑ j,‖z.macroY15 j‖)=(∑ i,‖z.macroY15 (e n i)‖)+∑ j : I,‖z.macroY15 j‖ at h
    rw [z.macroY_budget15] at h
    have hp : 0 ≤ ∑ i,‖z.macroY15 (e n i)‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    change z.k < C at hkn
    linarith only [hkn,h,hp]
  have hfar (j : I) : D ≤ ‖t-z.macroB15 j‖ := by
    have h := norm_sub_le t (t-z.macroB15 j)
    rw [show t-(t-z.macroB15 j)=z.macroB15 j by ring] at h
    have hp := hn j j.2
    change D+R < ‖z.macroB15 j‖ at hp
    linarith only [h,hp,ht]
  have hn' (j : I) : t-z.macroB15 j ≠ 0 := norm_pos_iff.mp (hD0.trans_le (hfar j))
  obtain ⟨h1,h2⟩ := far_resolvent_uniform15 (z.m:ℝ) (l:ℝ) C R D
    (fun j : I => z.macroY15 j) (fun j : I => z.macroB15 j) t z.mRpos.le (by positivity)
    hC hR hD hc hy (fun j => by simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using z.macroB_identity15 j) ht hfar
  have h3 : ((l:ℝ)+1)/((z.m:ℝ)+1) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (z.m:ℝ)+1)).2
    have hh := (div_le_iff₀ hε).1 hmn
    change 2*((l:ℝ)+1) ≤ (z.m:ℝ)*ε at hh
    linarith only [hh,hε]
  have h4 : (C+R+1)/D ≤ ε/2 := (div_le_div_of_nonneg_right (by linarith : C+R+1 ≤ C+R+2) hD0.le).trans hsmall
  exact ⟨hn',by linarith only [h1,h3,h4],h2.trans (hsmall.trans (by linarith))⟩

-- General log derivative of a finite product, with repeated roots allowed.
theorem log_derivative_fin15 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℂ) (t : ℂ) (hn : ∀ i,t-b i ≠ 0) :
    (∏ i,(X-C (b i):Polynomial ℂ)).derivative.eval t =
      resolvent15 b t*(∏ i,(t-b i)) := by
  rw [derivative_finset_linear8B Finset.univ b]
  unfold resolvent15
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (∏ j∈Finset.univ.erase i,(t-b j))*(t-b i)=∏ j,(t-b j) := Finset.prod_erase_mul _ _ hi
  rw [← hp]
  field_simp [hn i] <;> ring

-- The local factor includes the distinguished zero 1.  The far factor
-- contains all other roots not in the selected embedding.
def macroP15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) : Polynomial ℂ :=
  targetPolynomial 1 (fun i => d.macroB15 (e i))
def macroFar15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) :=
  fun j : {j : Fin d.m // j∉embeddingImage15 e} => d.macroB15 j

def macroLocalF15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ) : ℂ :=
  (macroP15 d e).derivative.eval t+(macroP15 d e).eval t*resolvent15 (macroFar15 d e) t

def macroLocalD15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ) : ℂ :=
  (macroP15 d e).derivative.derivative.eval t+(macroP15 d e).derivative.eval t*resolvent15 (macroFar15 d e) t+
  (macroP15 d e).eval t*resolventD15 (macroFar15 d e) t

theorem macroLocal_hasDeriv15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ)
    (hf : ∀ j,t-macroFar15 d e j ≠ 0) : HasDerivAt (macroLocalF15 d e) (macroLocalD15 d e t) t := by
  have h := ((macroP15 d e).derivative.hasDerivAt t).add
    (((macroP15 d e).hasDerivAt t).mul (resolvent_deriv15 (macroFar15 d e) t hf))
  convert h using 1 <;> simp [macroLocalF15,macroLocalD15] <;> ring

theorem macroLocal_factor15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ)
    (hf : ∀ j,t-macroFar15 d e j ≠ 0) :
    ((d.m:ℂ)+1)*(∏ j, (t-d.macroW15 j)) = macroLocalF15 d e t*(∏ j, (t-macroFar15 d e j)) := by
  classical
  have hs : targetPolynomial 1 d.macroB15=macroP15 d e*(∏ j,(X-C (macroFar15 d e j):Polynomial ℂ)) := by
    have hsplit := prod_embedding_split15 e (fun j => X-C (d.macroB15 j))
    change (X-C (1:ℂ))*(∏ j : Fin d.m, (X-C (d.macroB15 j))) =
      ((X-C (1:ℂ))*(∏ i : Fin l, (X-C (d.macroB15 (e i)))))*
        (∏ j : {j : Fin d.m // j∉embeddingImage15 e}, (X-C (macroFar15 d e j)))
    rw [hsplit]
    simp only [macroFar15, mul_assoc]
  have h := congrArg (Polynomial.eval t) d.macro_factor15
  rw [hs,Polynomial.derivative_mul] at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X] at h
  -- Reapply the product log derivative before distributing the product.
  rw [log_derivative_fin15 (macroFar15 d e) t hf] at h
  unfold macroLocalF15
  linear_combination -h

theorem macroLocal_nonzero15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ)
    (hf : ∀ j,t-macroFar15 d e j ≠ 0) (h : macroLocalF15 d e t ≠ 0) :
    ∀ j,t-d.macroW15 j ≠ 0 := by
  have hp : (∏ j : {j : Fin d.m // j∉embeddingImage15 e}, (t-macroFar15 d e j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  have he := macroLocal_factor15 d e t hf
  intro j hj
  have hz : (∏ i, (t-d.macroW15 i))=0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw [hz,mul_zero] at he
  exact mul_ne_zero h hp he.symm

-- Logarithmic derivative of the actual critical product minus the far
-- factors.  Only a neighborhood avoiding the finite far set is needed.
theorem macroLocal_logderivative15 {l : ℕ} (d : Counterexample12) (e : Fin l ↪ Fin d.m) (t : ℂ)
    (hf : ∀ j,t-macroFar15 d e j ≠ 0) (hF : macroLocalF15 d e t ≠ 0) :
    resolvent15 d.macroW15 t-resolvent15 (macroFar15 d e) t = macroLocalD15 d e t/macroLocalF15 d e t := by
  classical
  let p : Polynomial ℂ := ∏ j,(X-C (d.macroW15 j))
  let q : Polynomial ℂ := ∏ j,(X-C (macroFar15 d e j))
  let N : ℂ := (d.m:ℂ)+1
  have hW := macroLocal_nonzero15 d e t hf hF
  have hp : p.eval t ≠ 0 := by dsimp [p]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hW j)
  have hq : q.eval t ≠ 0 := by dsimp [q]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  have hpn : p.derivative.eval t=resolvent15 d.macroW15 t*p.eval t := by
    dsimp [p]; rw [log_derivative_fin15 d.macroW15 t hW]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have hqn : q.derivative.eval t=resolvent15 (macroFar15 d e) t*q.eval t := by
    dsimp [q]; rw [log_derivative_fin15 (macroFar15 d e) t hf]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have hne : ∀ᶠ u in 𝓝 t,∀ j,u-macroFar15 d e j ≠ 0 := by
    -- all the finitely many denominators are continuous and nonzero at t
    exact (Filter.eventually_all).2 (fun j => (continuous_id.sub continuous_const).continuousAt.eventually_ne (hf j))
  have he : (fun u => N*p.eval u) =ᶠ[𝓝 t] (fun u => macroLocalF15 d e u*q.eval u) := by
    filter_upwards [hne] with u hu
    simpa only [p,q,N,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using macroLocal_factor15 d e u hu
  have h1 := (p.hasDerivAt t).const_mul N
  have h2 := (macroLocal_hasDeriv15 d e t hf).mul (q.hasDerivAt t)
  have hder := h1.unique (h2.congr_of_eventuallyEq he)
  have hval : N*p.eval t=macroLocalF15 d e t*q.eval t := by simpa only [p,q,N,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using macroLocal_factor15 d e t hf
  rw [hpn,hqn] at hder
  apply (eq_div_iff hF).2
  apply (mul_right_cancel₀ hq)
  calc
    _ = resolvent15 d.macroW15 t*(N*p.eval t)-macroLocalF15 d e t*(resolvent15 (macroFar15 d e) t*q.eval t) := by rw [hval]; ring
    _ = macroLocalD15 d e t*q.eval t := by linear_combination hder


/-! Limits of the local critical equation and the strict local-root branch. -/

theorem target_eval_limits15 {l : ℕ} (b : ℕ → Fin l → ℂ) (c : Fin l → ℂ)
    (hb : ∀ i,Tendsto (fun n => b n i) atTop (𝓝 (c i)))
    (t : ℕ → ℂ) (z : ℂ) (ht : Tendsto t atTop (𝓝 z)) :
    Tendsto (fun n => (targetPolynomial 1 (b n)).eval (t n)) atTop (𝓝 ((targetPolynomial 1 c).eval z)) ∧
    Tendsto (fun n => (targetPolynomial 1 (b n)).derivative.eval (t n)) atTop (𝓝 ((targetPolynomial 1 c).derivative.eval z)) ∧
    Tendsto (fun n => (targetPolynomial 1 (b n)).derivative.derivative.eval (t n)) atTop (𝓝 ((targetPolynomial 1 c).derivative.derivative.eval z)) := by
  classical
  let a : ℕ → Fin (l+1) → ℂ := fun n => allRoots8 1 (b n)
  let A := allRoots8 1 c
  have ha (i : Fin (l+1)) : Tendsto (fun n => a n i) atTop (𝓝 (A i)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [a,A,allRoots8_zero] using (tendsto_const_nhds (x:=(1:ℂ)))
    · simpa [a,A,allRoots8_succ] using hb i
  have hp (s : Finset (Fin (l+1))) : Tendsto (fun n => ∏ i∈s, (t n-a n i)) atTop (𝓝 (∏ i∈s, (z-A i))) := by
    apply finite_prod_limit15 _
    intro i _
    exact ht.sub (ha i)
  have hprod (n : ℕ) : targetPolynomial 1 (b n)=∏ i,(X-C (a n i)) := target_as_full_product8 _ _
  have hprod' : targetPolynomial 1 c=∏ i,(X-C (A i)) := target_as_full_product8 _ _
  simp only [hprod,hprod',derivative_finset_linear8B,Polynomial.derivative_sum,Polynomial.eval_finset_sum,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact ⟨hp _,finite_sum_limit15 _ (fun i _ => hp _),finite_sum_limit15 _ (fun i _ => finite_sum_limit15 _ (fun j _ => hp _))⟩

-- A sequential form of uniform convergence on a fixed circle.  This
-- avoids dependence on a particular version of the uniform-limit API.
theorem compact_circle_uniform15 (F : ℕ → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R)
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (t : ℕ → ℂ) (z : ℂ),
      (∀ n,t n∈Metric.sphere c R) → z∈Metric.sphere c R →
      Tendsto t atTop (𝓝 z) → Tendsto (fun n => F (φ n) (t n)) atTop (𝓝 0)) :
    ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,∀ t∈Metric.sphere c R,‖F n t‖ ≤ ε := by
  intro ε hε
  by_contra hbad
  have hf : ∃ᶠ n in atTop,∃ t∈Metric.sphere c R,ε < ‖F n t‖ := by
    simp only [Filter.not_eventually,not_forall,Classical.not_imp,not_le] at hbad
    exact hbad.mono (fun n hn => by
      obtain ⟨t,ht,he⟩ := hn
      exact ⟨t,ht,he⟩)
  obtain ⟨φ,hφ,hsel⟩ := extraction_of_frequently_atTop hf
  choose t ht hnorm using hsel
  have hfreq : ∃ᶠ n in atTop,t n∈Metric.closedBall c R :=
    (Eventually.of_forall (fun n => by have hh := ht n; exact Metric.sphere_subset_closedBall hh)).frequently
  obtain ⟨z,_,ψ,hψ,hz⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  have hz' : z∈Metric.sphere c R := Metric.isClosed_sphere.mem_of_tendsto hz
    (Eventually.of_forall (fun n => ht (ψ n)))
  have hh := h (φ ∘ ψ) (hφ.comp hψ) (t ∘ ψ) z (fun n => ht (ψ n)) hz' hz
  have hnorm' : Tendsto (fun n => ‖F (φ (ψ n)) (t (ψ n))‖) atTop (𝓝 0) := by simpa [Function.comp_def] using hh.norm
  have hfalse : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [hnorm'.eventually (eventually_lt_nhds hε)] with n hn
    exact (not_lt_of_ge hn.le) (hnorm (ψ n))
  obtain ⟨n,hn⟩ := hfalse.exists
  exact hn

-- The local polynomial and its derivative converge at every convergent
-- sequence of points on a fixed circle.
theorem macro_local_moving_limit15 (d : ℕ → Counterexample12) (l : ℕ)
    (e : ∀ n,Fin l ↪ Fin (d n).m) (b : Fin l → ℂ) (K : ℝ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K))
    (hb : ∀ i,Tendsto (fun n => (d n).macroB15 (e n i)) atTop (𝓝 (b i)))
    (hes : ∀ R : ℝ,∀ᶠ n in atTop,∀ j : Fin (d n).m,
      j∉embeddingImage15 (e n) → R < ‖(d n).macroB15 j‖)
    (t : ℕ → ℂ) (z : ℂ) (ht : Tendsto t atTop (𝓝 z)) :
    let Q := targetPolynomial 1 b+(targetPolynomial 1 b).derivative
    Tendsto (fun n => macroLocalF15 (d n) (e n) (t n)) atTop (𝓝 (Q.eval z)) ∧
    Tendsto (fun n => macroLocalD15 (d n) (e n) (t n)) atTop (𝓝 (Q.derivative.eval z)) := by
  dsimp only
  let R := ‖z‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hT : ∀ᶠ n in atTop,‖t n‖ ≤ R := (ht.norm.eventually (eventually_lt_nhds (show ‖z‖ < R by dsimp [R]; linarith))).mono (fun _ h => h.le)
  have hs : Tendsto (fun n => resolvent15 (macroFar15 (d n) (e n)) (t n)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [macro_far_limits15 d l e K R hR hm hk hes (ε/2) (by positivity),hT] with n hn ht'
    rw [dist_eq_norm]
    exact (hn (t n) ht').2.1.trans_lt (by linarith)
  have hd : Tendsto (fun n => resolventD15 (macroFar15 (d n) (e n)) (t n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [macro_far_limits15 d l e K R hR hm hk hes (ε/2) (by positivity),hT] with n hn ht'
    rw [dist_zero_right]
    exact (hn (t n) ht').2.2.trans_lt (by linarith)
  obtain ⟨h0,h1,h2⟩ := target_eval_limits15 (fun n i => (d n).macroB15 (e n i)) b hb t z ht
  constructor
  · have h := h1.add (h0.mul hs)
    simpa [macroLocalF15,macroP15,Polynomial.eval_add,add_comm] using h
  · have h := (h2.add (h1.mul hs)).add (h0.mul hd)
    simpa [macroLocalD15,macroP15,Polynomial.derivative_add,Polynomial.eval_add,add_comm] using h

-- A strictly interior root of the limiting local polynomial is impossible.
-- Count roots on a small circle around that particular root, with no
-- assumptions on the multiplicities of the limiting roots.
theorem positive_radius_avoiding15 (s : Finset ℝ) (H : ℝ) (hH : 0 < H) :
    ∃ r : ℝ,0 < r ∧ r < H ∧ r∉s := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => exact ⟨H/2,by linarith,by linarith,by simp⟩
  | @insert a s ha ih =>
    by_cases h : 0 < a
    · obtain ⟨r,hr,hmin,hrs⟩ := ih (min H a) (lt_min hH h)
      exact ⟨r,hr,hmin.trans_le (min_le_left _ _),by simp [hrs,ne_of_lt (hmin.trans_le (min_le_right _ _))]⟩
    · obtain ⟨r,hr,hrH,hrs⟩ := ih H hH
      exact ⟨r,hr,hrH,by simp [hrs,show r ≠ a by linarith]⟩

theorem macro_strict_root_exclusion15 (d : ℕ → Counterexample12) (l : ℕ)
    (e : ∀ n,Fin l ↪ Fin (d n).m) (b : Fin l → ℂ) (K : ℝ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K))
    (hb : ∀ i,Tendsto (fun n => (d n).macroB15 (e n i)) atTop (𝓝 (b i)))
    (hes : ∀ R : ℝ,∀ᶠ n in atTop,∀ j : Fin (d n).m,
      j∉embeddingImage15 (e n) → R < ‖(d n).macroB15 j‖)
    (q : Fin (l+1) → ℂ) (hq : targetPolynomial 1 b+(targetPolynomial 1 b).derivative=∏ i,(X-C (q i)))
    (i₀ : Fin (l+1)) (hi₀ : ‖q i₀‖ < K) : False := by
  classical
  let c := q i₀
  obtain ⟨R,hR,hRK,hRa⟩ := positive_radius_avoiding15
    (Finset.univ.image (fun i => dist (q i) c)) (K-‖c‖) (by dsimp [c]; linarith)
  have hqR (i : Fin (l+1)) : dist (q i) c ≠ R := by
    intro h; exact hRa (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  let Q : Polynomial ℂ := ∏ i,(X-C (q i))
  let a : ℝ := ∏ i,|dist (q i) c-R|
  have ha : 0 < a := Finset.prod_pos (fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hqR i)))
  have hQ (t : ℂ) (ht : t∈Metric.sphere c R) : a ≤ ‖Q.eval t‖ := by
    have htr : dist t c=R := ht
    unfold Q a
    simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [← dist_eq_norm]
    rw [← htr]
    simpa only [dist_comm (q i) t] using abs_dist_sub_le (q i) t c
  have hQne (t : ℂ) (ht : t∈Metric.sphere c R) : Q.eval t ≠ 0 := norm_pos_iff.mp (ha.trans_le (hQ t ht))
  have hlim (φ : ℕ → ℕ) (hφ : StrictMono φ) (t : ℕ → ℂ) (z : ℂ) (ht : Tendsto t atTop (𝓝 z)) :=
    macro_local_moving_limit15 (d ∘ φ) l (fun n => e (φ n)) b K
      (hm.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) (fun i => (hb i).comp hφ.tendsto_atTop)
      (fun R => hφ.tendsto_atTop.eventually (hes R)) t z ht
  have hunif : ∀ᶠ n in atTop,∀ t∈Metric.sphere c R, ‖macroLocalF15 (d n) (e n) t-Q.eval t‖ ≤ a/2 := by
    apply compact_circle_uniform15 _ c R hR _ (a/2) (by positivity)
    intro φ hφ t z _ _ ht
    have hh := (hlim φ hφ t z ht).1
    dsimp only at hh
    rw [hq] at hh
    have h := hh.sub (Q.continuous.continuousAt.tendsto.comp ht)
    simpa [Q,Function.comp_def] using h
  have hratio : ∀ᶠ n in atTop,∀ t∈Metric.sphere c R,
      ‖macroLocalD15 (d n) (e n) t/macroLocalF15 (d n) (e n) t-Q.derivative.eval t/Q.eval t‖ ≤ 1/(2*R) := by
    apply compact_circle_uniform15 _ c R hR _ (1/(2*R)) (by positivity)
    intro φ hφ t z _ hz ht
    obtain ⟨h1,h2⟩ := hlim φ hφ t z ht
    dsimp only at h1 h2
    rw [hq] at h1 h2
    have h1' : Tendsto (fun n => macroLocalF15 (d (φ n)) (e (φ n)) (t n)) atTop (𝓝 (Q.eval z)) := h1
    have h2' : Tendsto (fun n => macroLocalD15 (d (φ n)) (e (φ n)) (t n)) atTop (𝓝 (Q.derivative.eval z)) := h2
    have h := (h2'.div h1' (hQne z hz)).sub
      ((Q.derivative.continuous.continuousAt.tendsto.comp ht).div (Q.continuous.continuousAt.tendsto.comp ht) (hQne z hz))
    simpa only [Function.comp_apply,sub_self] using h
  have hEv : ∀ᶠ (n : ℕ) in atTop,False := by
    filter_upwards [hunif,hratio,hes (‖c‖+R),hk.eventually (eventually_gt_nhds (show ‖c‖+R < K by linarith))] with n hF hD hfar hkn
    let w := (d n).macroW15
    let p := macroFar15 (d n) (e n)
    have hw (j : Fin (d n).m) : R < dist (w j) c := by
      have hh := norm_add_le (w j-c) c
      rw [sub_add_cancel,← dist_eq_norm] at hh
      have hw' := (d n).macro_excluded15 j
      change (d n).k < ‖w j‖ at hw'
      linarith only [hh,hw',hkn]
    have hp (j : {j : Fin (d n).m // j∉embeddingImage15 (e n)}) : R < dist (p j) c := by
      have hh := norm_add_le (p j-c) c
      rw [sub_add_cancel,← dist_eq_norm] at hh
      have h := hfar j j.2
      change ‖c‖+R < ‖p j‖ at h
      linarith only [hh,h]
    have he (t : ℂ) (ht : t∈Metric.sphere c R) : ‖resolvent15 w t-resolvent15 q t-resolvent15 p t‖ ≤ 1/(2*R) := by
      have hf (j : {j : Fin (d n).m // j∉embeddingImage15 (e n)}) : t-p j ≠ 0 := by
        intro hh; have hh' := sub_eq_zero.mp hh
        have hhR := hp j
        rw [← hh'] at hhR
        exact (not_lt_of_ge (le_of_eq ht)) hhR
      have hFn : macroLocalF15 (d n) (e n) t ≠ 0 := by
        intro hz
        have hh := hF t ht
        rw [hz,zero_sub,norm_neg] at hh
        linarith only [hh,hQ t ht,ha]
      have hlog := macroLocal_logderivative15 (d n) (e n) t hf hFn
      have hqne (i : Fin (l+1)) : t-q i ≠ 0 := by
        intro h; exact hqR i (by rw [← sub_eq_zero.mp h]; exact ht)
      have hQlog : Q.derivative.eval t/Q.eval t=resolvent15 q t := by
        apply (div_eq_iff (hQne t ht)).2
        unfold Q
        rw [log_derivative_fin15 q t hqne]
        simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
      have hDt := hD t ht
      rw [hQlog] at hDt
      calc
        _=‖macroLocalD15 (d n) (e n) t/macroLocalF15 (d n) (e n) t-resolvent15 q t‖ := by
          change ‖resolvent15 (d n).macroW15 t-resolvent15 q t-resolvent15 (macroFar15 (d n) (e n)) t‖ = _
          rw [← hlog]
          congr 1 <;> ring
        _ ≤ _ := hDt
    have hcnt := circle_count_difference15 w q p c R (1/(2*R)) hR
      (fun i => (hw i).ne') hqR hp he (by field_simp [hR.ne']; norm_num)
    have hz : (Finset.univ.filter (fun i => dist (w i) c < R)).card=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_lt_of_ge (hw i).le) (Finset.mem_filter.mp hi).2
    have hpos : 0 < (Finset.univ.filter (fun i => dist (q i) c < R)).card := Finset.card_pos.mpr
      ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [c] using hR⟩⟩
    omega
  obtain ⟨n,hn⟩ := hEv.exists
  exact hn


/-! The exceptional case: exactly one other local zero, K=1.
We retain the exact factor T in both coefficient errors. -/

-- Generic logarithmic-derivative identity for a quotient of factored
-- polynomials.  The identity is local, so it also applies to a rational
-- function with all its poles outside the chosen circle.
theorem rational_factor_log15 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℂ) (p : κ → ℂ) (F : ℂ → ℂ) (FD t : ℂ)
    (hf : ∀ i,t-p i ≠ 0) (hF : F t ≠ 0) (hD : HasDerivAt F FD t)
    (he : (fun z : ℂ => ∏ i, (z-u i)) =ᶠ[𝓝 t] (fun z => F z*(∏ i, (z-p i)))) :
    (∀ i,t-u i ≠ 0) ∧ resolvent15 u t-resolvent15 p t=FD/F t := by
  classical
  let A : Polynomial ℂ := ∏ i,(X-C (u i))
  let B : Polynomial ℂ := ∏ i,(X-C (p i))
  have hval : A.eval t=F t*B.eval t := by
    have hh : (∏ i, (t-u i)) = F t*(∏ i, (t-p i)) := by
      have hh : {z : ℂ | (∏ i, (z-u i)) = F z*(∏ i, (z-p i))} ∈ 𝓝 t := he
      exact (show t ∈ {z : ℂ | (∏ i, (z-u i)) = F z*(∏ i, (z-p i))} from mem_of_mem_nhds hh)
    simpa only [A,B,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using hh
  have hB : B.eval t ≠ 0 := by
    simp only [B,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  have hA : A.eval t ≠ 0 := by rw [hval]; exact mul_ne_zero hF hB
  have hu (i : ι) : t-u i ≠ 0 := by
    intro hi
    apply hA
    simp only [A,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  refine ⟨hu,?_⟩
  have he' : (fun z => A.eval z) =ᶠ[𝓝 t] (fun z => F z*B.eval z) := by
    simpa only [A,B,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using he
  have hder := (A.hasDerivAt t).unique ((hD.mul (B.hasDerivAt t)).congr_of_eventuallyEq he')
  have h1 : A.derivative.eval t=resolvent15 u t*A.eval t := by
    unfold A; rw [log_derivative_fin15 u t hu]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have h2 : B.derivative.eval t=resolvent15 p t*B.eval t := by
    unfold B; rw [log_derivative_fin15 p t hf]; simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [h1,h2,hval] at hder
  apply (eq_div_iff hF).2
  apply (mul_right_cancel₀ hB)
  linear_combination hder

-- Explicit monic quadratic factorization of Q0.
theorem localQ0_factors15 (m : ℝ) (x : ℂ) :
    ∃ u v : ℂ, (∀ t : ℂ,localQ015 m x t=(t-u)*(t-v)) ∧
      u+v=(m:ℂ)*(x-1) ∧ u*v= -x := by
  let U : ℂ := (m:ℂ)*(x-1)
  let P : Polynomial ℂ := X^2-C U*X-C x
  have hdle : P.natDegree ≤ 2 := by
    dsimp [P]
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    apply max_le
    · apply le_trans (Polynomial.natDegree_sub_le _ _)
      apply max_le
      · simp
      · exact (Polynomial.natDegree_mul_le.trans (by simp))
    · simp
  have hcoeff : P.coeff 2=1 := by simp [P,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  have hd : P.natDegree=2 := le_antisymm hdle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmon : P.Monic := by unfold Polynomial.Monic; rw [← Polynomial.coeff_natDegree,hd,hcoeff]
  obtain ⟨q,hq⟩ := monic_factor15 P hmon 2 hd
  let u := q 0
  let v := q 1
  have hf : P=(X-C u)*(X-C v) := by simpa [u,v,Fin.prod_univ_two] using hq
  have hf' : P=X^2-C (u+v)*X+C (u*v) := by rw [hf,map_add,map_mul]; ring
  have hp0 := congrArg (Polynomial.eval 0) hf'
  have hp1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hf'
  have hprod : u*v= -x := by simpa [P] using hp0.symm
  have hsum : u+v=U := by
    simp [P,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] at hp1
    linear_combination hp1
  refine ⟨u,v,fun t => ?_,hsum,hprod⟩
  have hh := congrArg (Polynomial.eval t) hf
  simpa [P,U,localQ015] using hh

-- A root of a monic quadratic with |U| ≤ L and |V| ≤ 2 lies inside L+2.
theorem quadratic_root_bound15 (U V z : ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hU : ‖U‖ ≤ L) (hV : ‖V‖ ≤ 2) (hz : z^2-U*z+V=0) : ‖z‖ < L+2 := by
  have he : z^2=U*z-V := by linear_combination hz
  have h := norm_sub_le (U*z) V
  rw [← he,norm_pow,norm_mul] at h
  have hh := mul_le_mul_of_nonneg_right hU (norm_nonneg z)
  by_contra! hn
  have h1 := mul_nonneg (show 0 ≤ ‖z‖-L-2 by linarith) (norm_nonneg z)
  have h2 : 2 ≤ ‖z‖ := by linarith
  nlinarith only [h,hh,hV,h1,h2]

-- Constants for the finite two-root exclusion; their size is irrelevant
-- to the asymptotic theorem. The threshold depends only on L.
def twoRadius15 (L : ℝ) := L+4
def twoError15 (L : ℝ) := 4*((twoRadius15 L+1)*(twoRadius15 L+1+2*L)+2*twoRadius15 L+2+2*L)
def twoLogError15 (L : ℝ) := (2+2*(2*twoRadius15 L+L))*twoError15 L
def twoCoeffError15 (L : ℝ) := 3*(twoRadius15 L)^3*twoLogError15 L

set_option maxHeartbeats 60000000 in
theorem macro_two_finite_exclusion15 (d : Counterexample12) (e : Fin 1 ↪ Fin d.m) (L : ℝ)
    (hL : 0 ≤ L)
    (hm₁ : 32*(L+2) ≤ (d.m:ℝ))
    (hm₂ : 4*(twoRadius15 L+1) ≤ (d.m:ℝ))
    (hm₃ : 4*twoError15 L ≤ (d.m:ℝ))
    (hm₄ : 4*twoRadius15 L*twoLogError15 L ≤ (d.m:ℝ))
    (hm₅ : 4*twoCoeffError15 L ≤ (d.m:ℝ))
    (hx : 3/4 ≤ ‖d.macroY15 (e 0)‖) (hx' : ‖d.macroY15 (e 0)‖ ≤ 2)
    (hU : ‖(d.m:ℂ)*(d.macroY15 (e 0)-1)‖ ≤ L)
    (hT : (∑ j : {j : Fin d.m // j∉embeddingImage15 e},‖d.macroY15 j‖) ≤ 1/4) : False := by
  classical
  let m : ℝ := d.m
  let N : ℂ := (d.m:ℂ)+1
  let R := twoRadius15 L
  let C₀ := twoError15 L
  let E := twoLogError15 L
  let C := twoCoeffError15 L
  let x := d.macroY15 (e 0)
  let I := {j : Fin d.m // j∉embeddingImage15 e}
  let y : I → ℂ := fun j => d.macroY15 j
  let b : I → ℂ := macroFar15 d e
  let T : ℝ := ∑ j,‖y j‖
  let W : Fin d.m → ℂ := d.macroW15
  let aug : Sum (Fin d.m) Unit → ℂ := Sum.elim W (fun _ => -(m:ℂ))
  have hm : 0 < m := d.mRpos
  have hR : 4 ≤ R := by dsimp [R,twoRadius15]; linarith
  have hR0 : 0 < R := by linarith
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,twoError15]; positivity
  have hE : 0 ≤ E := by dsimp [E,twoLogError15]; positivity
  have hC : 0 ≤ C := by dsimp [C,twoCoeffError15]; positivity
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change T ≤ 1/4 at hT
  change ‖(d.m:ℂ)*(x-1)‖ ≤ L at hU
  have hU' : ‖(m:ℂ)*(x-1)‖ ≤ L := by simpa [m] using hU
  have hK : d.k=‖x‖+T := by
    have hh := sum_embedding_split15 e (fun j => ‖d.macroY15 j‖)
    rw [d.macroY_budget15,Fin.sum_univ_one] at hh
    exact hh
  have hc : (Fintype.card I:ℝ)=m-1 := by
    have hh := card_embedding_compl15 e
    simp only [Fintype.card_fin] at hh
    change Fintype.card I + 1 = d.m at hh
    have hh' : (Fintype.card I:ℝ)+1=m := by
      change (Fintype.card I:ℝ)+1=(d.m:ℝ)
      exact_mod_cast hh
    linarith only [hh']
  have hb (j : I) : b j=((m+1:ℝ):ℂ)*y j-(m:ℂ) := by
    simpa [b,y,m,macroFar15] using d.macroB_identity15 j
  have hfar (t : ℂ) (ht : ‖t‖ ≤ R) (j : I) : m/2 ≤ ‖t-b j‖ := by
    rw [hb j,show t-(((m+1:ℝ):ℂ)*y j-(m:ℂ))=t+(m:ℂ)-((m+1:ℝ):ℂ)*y j by ring]
    exact macro_far_denominator15 m R t (y j) hm₂ hR0.le ht
      ((Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ j)).trans hT)
  have hfn (t : ℂ) (ht : ‖t‖ ≤ R) (j : I) : t-b j ≠ 0 := norm_pos_iff.mp (by linarith only [hfar t ht j,hm])
  have hp (t : ℂ) : (macroP15 d e).eval t=localP215 m x t := by
    unfold macroP15 targetPolynomial localP215
    simp only [Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Fin.prod_univ_one]
    rw [d.macroB_identity15]
    simp [m,x] <;> ring_nf <;> simp
  have hpD (t : ℂ) : (macroP15 d e).derivative.eval t=localP2D15 m x t := by
    have h := ((macroP15 d e).hasDerivAt t).unique ((localP2_deriv15 m x t).congr_of_eventuallyEq (Eventually.of_forall hp))
    exact h
  let Q := localQ015 m x
  let QD : ℂ → ℂ := fun t => 2*t-(m:ℂ)*(x-1)
  let F : ℂ → ℂ := fun t => Q t+localP215 m x t*farCorrection15 m y t
  let FD : ℂ → ℂ := fun t => QD t+localP2D15 m x t*farCorrection15 m y t+localP215 m x t*farCorrectionD15 m y t
  have heq (t : ℂ) (ht : ‖t‖ ≤ R) : (t+(m:ℂ))/N*macroLocalF15 d e t=F t := by
    have hn (j : I) : t+(m:ℂ)-((m+1:ℝ):ℂ)*y j ≠ 0 := by
      have hh := hfn t ht j
      rw [hb j] at hh
      convert hh using 1 <;> ring
    have he := local_two_equation15 m x t y (by linarith) hc hn
    have hres : resolvent15 b t=∑ j : I,(t+(m:ℂ)-((m+1:ℝ):ℂ)*y j)⁻¹ := by
      unfold resolvent15
      apply Finset.sum_congr rfl
      intro j _; rw [hb j]; congr 1; ring
    change (t+(m:ℂ))/N*((macroP15 d e).derivative.eval t+(macroP15 d e).eval t*resolvent15 b t)=F t
    rw [hp,hpD,hres]
    simpa [N,m,F,Q] using he
  -- The identity is valid on any neighborhood avoiding the far poles,
  -- including a neighborhood of the circle rather than just its interior.
  have hEqAny (t : ℂ) (ht : ∀ j : I,t-b j ≠ 0) : (t+(m:ℂ))/N*macroLocalF15 d e t=F t := by
    have hn (j : I) : t+(m:ℂ)-((m+1:ℝ):ℂ)*y j ≠ 0 := by
      have hh := ht j; rw [hb j] at hh; convert hh using 1 <;> ring
    have hres : resolvent15 b t=∑ j : I,(t+(m:ℂ)-((m+1:ℝ):ℂ)*y j)⁻¹ := by
      unfold resolvent15
      apply Finset.sum_congr rfl
      intro j _; rw [hb j]; congr 1; ring
    change (t+(m:ℂ))/N*((macroP15 d e).derivative.eval t+(macroP15 d e).eval t*resolvent15 b t)=F t
    rw [hp,hpD,hres]
    simpa [N,m,F,Q] using local_two_equation15 m x t y (by linarith) hc hn
  have hFact (t : ℂ) (ht : ∀ j : I,t-b j ≠ 0) :
      (∏ i, (t-aug i))=F t*(∏ j, (t-b j)) := by
    have hh := macroLocal_factor15 d e t ht
    have h := congrArg (fun z : ℂ => (t+(m:ℂ))/N*z) hh
    change (t+(m:ℂ))/N*(N*(∏ j, (t-W j)))=(t+(m:ℂ))/N*(macroLocalF15 d e t*(∏ j, (t-b j))) at h
    have hN : N ≠ 0 := degree_complex_ne_zero d.m
    have h₁ : (t+(m:ℂ))/N*N=t+(m:ℂ) := by field_simp [hN]
    rw [← mul_assoc,h₁,← mul_assoc,hEqAny t ht] at h
    simp only [aug,Fintype.prod_sum_type,Finset.univ_unique,Finset.prod_singleton,Sum.elim_inl,Sum.elim_inr,sub_neg_eq_add]
    simpa only [mul_comm] using h
  obtain ⟨u,v,huv,hsum,hprod⟩ := localQ0_factors15 m x
  let V : Fin 2 → ℂ := ![u,v]
  have hu : ‖u‖ < L+2 := by
    apply quadratic_root_bound15 ((m:ℂ)*(x-1)) (-x) u L hL hU' (by simpa [x] using hx')
    have h := huv u; simp [localQ015] at h; simpa [sub_eq_add_neg] using h
  have hv : ‖v‖ < L+2 := by
    apply quadratic_root_bound15 ((m:ℂ)*(x-1)) (-x) v L hL hU' (by simpa [x] using hx')
    have h := huv v; simp [localQ015] at h; simpa [sub_eq_add_neg] using h
  have hV (i : Fin 2) : ‖V i‖ < R := by
    fin_cases i <;> simp [V] <;> dsimp [R,twoRadius15] <;> linarith
  have hQ (t : ℂ) (ht : ‖t‖=R) : 1 ≤ ‖Q t‖ := by
    have h1 := norm_sub_le t u
    have h2 := norm_sub_le t v
    have hh1 := norm_add_le (t-u) u
    have hh2 := norm_add_le (t-v) v
    rw [sub_add_cancel,ht] at hh1 hh2
    have hR' : R = L+4 := rfl
    have h1' : 1 ≤ ‖t-u‖ := by linarith only [hh1,hu,hR',hL]
    have h2' : 1 ≤ ‖t-v‖ := by linarith only [hh2,hv,hR',hL]
    change 1 ≤ ‖localQ015 m x t‖
    rw [huv,norm_mul]
    simpa using mul_le_mul h1' h2' (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg _)
  have hQD (t : ℂ) (ht : ‖t‖=R) : ‖QD t‖ ≤ 2*R+L := by
    unfold QD
    have h := norm_sub_le (2*t) ((m:ℂ)*(x-1))
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,ht] at h
    linarith only [h,hU']
  let δ : ℝ := C₀*T/m
  let ε : ℝ := E*T/m
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hC₀ hT0) hm.le
  have hδsmall : δ ≤ 1/2 := by
    apply (div_le_iff₀ hm).2
    have h1 := mul_le_mul_of_nonneg_left hT hC₀
    change 4*C₀ ≤ m at hm₃
    linarith only [h1,hm₃,hC₀]
  have hεsmall : R*ε < 1 := by
    change 4*R*E ≤ m at hm₄
    have h1 := mul_le_mul_of_nonneg_left hT (mul_nonneg hR0.le hE)
    have h2 : R*E*T < m := by nlinarith only [h1,hm₄,hm,mul_nonneg hR0.le hE]
    dsimp [ε]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hm).2 (by simpa only [mul_assoc, one_mul] using h2)
  have hfnz (t : ℂ) (ht : ‖t‖=R) : F t ≠ 0 := by
    obtain ⟨h1,h2⟩ := local_two_error_bounds15 m R L x t y hm₂ hR0.le hL ht.le hU' hT
    change ‖localP215 m x t*farCorrection15 m y t‖ ≤ δ at h1
    have hh := norm_sub_le (F t) (localP215 m x t*farCorrection15 m y t)
    rw [show F t-localP215 m x t*farCorrection15 m y t=Q t by dsimp [F]; ring] at hh
    exact norm_pos_iff.mp (by linarith only [hQ t ht,hh,h1,hδsmall])
  have hFD (t : ℂ) (ht : ∀ j : I,t-b j ≠ 0) : HasDerivAt F (FD t) t := by
    have hn (j : I) : t+(m:ℂ)-((m+1:ℝ):ℂ)*y j ≠ 0 := by
      have hh := ht j; rw [hb j] at hh; convert hh using 1 <;> ring
    have h := (localQ0_deriv15 m x t).add ((localP2_deriv15 m x t).mul (farCorrection_deriv15 m y t hn))
    convert h using 1 <;> simp [F,FD,Q,QD] <;> ring
  have hlog (t : ℂ) (ht : ‖t‖=R) : (∀ i,t-aug i ≠ 0) ∧
      ‖resolvent15 aug t-resolvent15 V t-resolvent15 b t‖ ≤ ε := by
    have hnear : ∀ᶠ z in 𝓝 t,∀ j : I,z-b j ≠ 0 := by
      exact (Filter.eventually_all).2 (fun j => (continuous_id.sub continuous_const).continuousAt.eventually_ne (hfn t ht.le j))
    have he : (fun z : ℂ => ∏ i, (z-aug i)) =ᶠ[𝓝 t] (fun z => F z*(∏ j, (z-b j))) := hnear.mono (fun z hz => hFact z hz)
    obtain ⟨haug,hlog⟩ := rational_factor_log15 aug b F (FD t) t (hfn t ht.le) (hfnz t ht) (hFD t (hfn t ht.le)) he
    refine ⟨haug,?_⟩
    have hQlog : QD t/Q t=resolvent15 V t := by
      have hn (i : Fin 2) : t-V i ≠ 0 := by
        intro he; have h := hV i; rw [← sub_eq_zero.mp he,ht] at h; exact (lt_irrefl _) h
      have hp : Q t=∏ i, (t-V i) := by simp [Q,huv,Fin.prod_univ_two,V]
      have hD : QD t=(∑ i,(t-V i)⁻¹)*(∏ i, (t-V i)) := by
        have hn0 := hn 0; have hn1 := hn 1
        simp [V] at hn0 hn1
        simp [QD,Fin.sum_univ_two,Fin.prod_univ_two,V]
        rw [← hsum]
        field_simp [hn0,hn1] <;> ring
      apply (div_eq_iff (norm_pos_iff.mp (by linarith only [hQ t ht]))).2
      rw [hp,hD]
      rfl
    obtain ⟨h1,h2⟩ := local_two_error_bounds15 m R L x t y hm₂ hR0.le hL ht.le hU' hT
    change ‖localP215 m x t*farCorrection15 m y t‖ ≤ δ at h1
    change ‖localP2D15 m x t*farCorrection15 m y t+localP215 m x t*farCorrectionD15 m y t‖ ≤ δ at h2
    have hh := logderivative_perturbation15 (Q t) (QD t)
      (localP215 m x t*farCorrection15 m y t)
      (localP2D15 m x t*farCorrection15 m y t+localP215 m x t*farCorrectionD15 m y t)
      1 (2*R+L) δ (by norm_num) (by positivity) hδ (hQ t ht) (hQD t ht) h1 h2 (by simpa using hδsmall)
    have hcoef : ε=(2+2*(2*R+L))*δ := by
      change twoLogError15 L*T/m=(2+2*(2*R+L))*(C₀*T/m)
      change ((2+2*(2*R+L))*C₀)*T/m=(2+2*(2*R+L))*(C₀*T/m)
      ring
    have hFD_eq : FD t=QD t+(localP2D15 m x t*farCorrection15 m y t+
        localP215 m x t*farCorrectionD15 m y t) := by
      dsimp only [FD]
      rw [add_assoc]
    have hle : ‖FD t/F t-QD t/Q t‖ ≤ ε := by
      rw [hcoef,hFD_eq]
      first
      | simpa only [F,one_pow,one_mul,mul_one,div_one] using hh
      | convert hh using 1 <;> simp only [F] <;> ring
    rw [hQlog] at hle
    calc
      _=‖FD t/F t-resolvent15 V t‖ := by rw [← hlog]; ring_nf
      _ ≤ _ := hle
  have hfarout (j : I) : R < dist (b j) (0:ℂ) := by
    rw [dist_zero_right]
    have hh := hfar 0 (by simpa using hR0.le) j
    rw [zero_sub,norm_neg] at hh
    change 4*(R+1) ≤ m at hm₂
    linarith only [hh,hm₂,hR]
  have haugout (i : Sum (Fin d.m) Unit) : dist (aug i) (0:ℂ) ≠ R := by
    intro he
    have hn := (hlog (aug i) (by simpa using he)).1 i
    exact hn (sub_self _)
  have hVout (i : Fin 2) : dist (V i) (0:ℂ) ≠ R := by simpa using (hV i).ne
  have hdiff (t : ℂ) (ht : t∈Metric.sphere (0:ℂ) R) :
      ‖resolvent15 aug t-resolvent15 V t-resolvent15 b t‖ ≤ ε := (hlog t (by simpa using ht)).2
  have hcount := circle_count_difference15 aug V b 0 R ε hR0 haugout hVout hfarout hdiff hεsmall
  have hA (j : ℕ) : circleMoment15 aug 0 R j=circleMoment15 W 0 R j := by
    unfold circleMoment15
    rw [Fintype.sum_sum_type]
    have hmo : R < ‖(-(m:ℂ))‖ := by rw [norm_neg,Complex.norm_of_nonneg hm.le]; change 4*(R+1) ≤ m at hm₂; linarith
    have hout : ¬ dist (-(m:ℂ)) (0:ℂ) < R := by
      rw [dist_zero_right]
      exact not_lt_of_gt hmo
    simp only [aug,Sum.elim_inl,Sum.elim_inr,if_neg hout,Finset.sum_const_zero,add_zero]
  have hVC (j : ℕ) : circleMoment15 V 0 R j=u^j+v^j := by
    unfold circleMoment15
    simp only [dist_zero_right]
    simp_rw [if_pos (hV _)]
    simp [Fin.sum_univ_two,V]
  have hcountC : circleMoment15 aug 0 R 0=circleMoment15 V 0 R 0 := by simp only [circleMoment_zero15,hcount]
  rw [hA,hVC] at hcountC
  simp only [pow_zero] at hcountC
  let s := Finset.univ.filter (fun i : Fin d.m => dist (W i) (0:ℂ) < R)
  have hs : s.card=2 := by
    rw [circleMoment_zero15] at hcountC
    change (s.card:ℂ)=1+1 at hcountC
    have hcount2 : (s.card:ℂ)=2 := by rw [hcountC] <;> norm_num
    exact_mod_cast hcount2
  obtain ⟨i,j,hij,hsij⟩ := Finset.card_eq_two.mp hs
  have hi : i∈s := by rw [hsij]; simp
  have hj : j∈s := by rw [hsij]; simp
  have hiR : ‖W i‖ ≤ R := (by simpa [s] using (Finset.mem_filter.mp hi).2 : ‖W i‖ < R).le
  have hjR : ‖W j‖ ≤ R := (by simpa [s] using (Finset.mem_filter.mp hj).2 : ‖W j‖ < R).le
  have hWC (k : ℕ) : circleMoment15 W 0 R k=(W i)^k+(W j)^k := by
    unfold circleMoment15
    rw [← Finset.sum_filter]
    change ∑ a∈s,(W a)^k=_
    rw [hsij]
    simp [hij]
  have h1 := circle_moment_difference15 aug V b 0 R ε hR0 haugout hVout hfarout hdiff 1
  have h2 := circle_moment_difference15 aug V b 0 R ε hR0 haugout hVout hfarout hdiff 2
  rw [hA,hVC,hWC] at h1 h2
  simp only [norm_zero,zero_add,pow_one] at h1
  simp only [norm_zero,zero_add] at h2
  have h1' : ‖W i+W j-(u+v)‖ ≤ R^2*ε := by convert h1 using 1 <;> ring
  have h2' : ‖(W i)^2+(W j)^2-(u^2+v^2)‖ ≤ R^3*ε := by convert h2 using 1 <;> ring
  have hv' := quadratic_coeff_from_moments15 (W i) (W j) u v R (R^2*ε) (R^3*ε) hR0.le hiR hjR
    (by dsimp [R,twoRadius15]; linarith) (by dsimp [R,twoRadius15]; linarith) h1' h2'
  have hCeq : C*T/m=3*R^3*ε := by
    change (3*R^3*E)*T/m=3*R^3*(E*T/m)
    ring
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg hE hT0) hm.le
  have h1'' : R^2*ε ≤ C*T/m := by
    rw [hCeq]
    have h := mul_le_mul_of_nonneg_right (show R^2 ≤ 3*R^3 by nlinarith only [hR,mul_nonneg (sq_nonneg R) (show 0 ≤ 3*R-1 by linarith)]) hε
    exact h
  have h2'' : 2*R*(R^2*ε)+(R^3*ε)/2 ≤ C*T/m := by
    rw [hCeq]
    nlinarith only [mul_nonneg (show 0 ≤ R^3 by positivity) hε]
  have hUe : ‖W i+W j-(m:ℂ)*(x-1)‖ ≤ C*T/m := by rw [← hsum]; exact h1'.trans h1''
  have hVe : ‖W i*W j-(-x)‖ ≤ C*T/m := by rw [← hprod]; exact hv'.trans h2''
  apply quadratic_boundary_exclusion15 m C L T x (W i) (W j) hm₁ hL hC hm₅ hT0 hx hU' hUe hVe
  · rw [← hK]; exact d.macro_excluded15 i
  · rw [← hK]; exact d.macro_excluded15 j


/-! Assembly of the macro exclusion, and then the unconditional main theorem. -/

-- P+P' remains monic and has exactly the degree of P.
theorem monic_add_derivative15 (P : Polynomial ℂ) (hP : P.Monic) (d : ℕ)
    (hd : P.natDegree=d) (hd0 : 0 < d) :
    (P+P.derivative).Monic ∧ (P+P.derivative).natDegree=d := by
  have hD : P.derivative.natDegree < d := by
    rw [← hd]
    first | exact Polynomial.natDegree_derivative_lt (by omega) | exact P.natDegree_derivative_lt (by omega) | exact?
  have hle : (P+P.derivative).natDegree ≤ d := (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq hd) hD.le)
  have hc : (P+P.derivative).coeff d=1 := by
    rw [Polynomial.coeff_add,Polynomial.coeff_eq_zero_of_natDegree_lt hD,add_zero,← hd,Polynomial.coeff_natDegree,hP.leadingCoeff]
  have hde : (P+P.derivative).natDegree=d := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by unfold Polynomial.Monic; rw [← Polynomial.coeff_natDegree,hde,hc],hde⟩

theorem local_Q_factors15 {l : ℕ} (b : Fin l → ℂ) :
    ∃ q : Fin (l+1) → ℂ, targetPolynomial 1 b+(targetPolynomial 1 b).derivative=∏ i,(X-C (q i)) := by
  let P := targetPolynomial 1 b
  have hP : P.Monic := target_monic _ _
  have hd : P.natDegree=l+1 := target_natDegree _ _
  obtain ⟨hmon,hdeg⟩ := monic_add_derivative15 P hP (l+1) hd (by omega)
  exact monic_factor15 (P+P.derivative) hmon (l+1) hdeg

-- Along a sequence with one selected root and K=1, all other rescaled
-- roots have total modulus tending to zero, and m(x-1) is bounded.
theorem macro_two_limit_exclusion15 (d : ℕ → Counterexample12)
    (e : ∀ n,Fin 1 ↪ Fin (d n).m) (b : Fin 1 → ℂ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 1))
    (hb : ∀ i,Tendsto (fun n => (d n).macroB15 (e n i)) atTop (𝓝 (b i))) : False := by
  classical
  let x : ℕ → ℂ := fun n => (d n).macroY15 (e n 0)
  let T : ℕ → ℝ := fun n => ∑ j : {j : Fin (d n).m // j∉embeddingImage15 (e n)},‖(d n).macroY15 j‖
  let L := ‖b 0‖+2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hx : Tendsto x atTop (𝓝 1) := macro_selected_Y_limit15 d (fun n => e n 0) (b 0) hm (hb 0)
  have hr : Tendsto (fun n => ‖x n‖) atTop (𝓝 1) := by simpa using hx.norm
  have hT (n : ℕ) : T n=(d n).k-‖x n‖ := by
    have he := sum_embedding_split15 (e n) (fun j => ‖(d n).macroY15 j‖)
    rw [(d n).macroY_budget15,Fin.sum_univ_one] at he
    change (d n).k=‖x n‖+T n at he
    linarith only [he]
  have hTl : Tendsto T atTop (𝓝 0) := by
    have h := hk.sub hr
    simpa only [← hT,sub_self] using h
  have hU : ∀ᶠ n in atTop,‖((d n).m:ℂ)*(x n-1)‖ ≤ L := by
    filter_upwards [(hb 0).norm.eventually (eventually_lt_nhds (show ‖b 0‖ < ‖b 0‖+1 by linarith))] with n hn
    let z := d n
    have he : x n-1=(z.macroB15 (e n 0)-1)/((z.m:ℂ)+1) := by
      dsimp [x,z]
      rw [(d n).macroY_identity15]
      ring
    have hN : ‖(z.m:ℂ)+1‖=(z.m:ℝ)+1 := by simpa using degree_norm z.m 1
    have hm0 : 0 ≤ (z.m:ℝ) := z.mRpos.le
    have hbn : ‖z.macroB15 (e n 0)-1‖ ≤ L := by
      have h := norm_sub_le (z.macroB15 (e n 0)) (1:ℂ)
      rw [norm_one] at h
      change ‖z.macroB15 (e n 0)‖ < ‖b 0‖+1 at hn
      dsimp [L]
      linarith only [h,hn]
    change ‖(z.m:ℂ)*(x n-1)‖ ≤ L
    rw [he,norm_mul,norm_div,Complex.norm_natCast,hN]
    calc
      _ ≤ ((z.m:ℝ)+1)*(‖z.macroB15 (e n 0)-1‖/((z.m:ℝ)+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=‖z.macroB15 (e n 0)-1‖ := by field_simp [show (z.m:ℝ)+1 ≠ 0 by positivity]
      _ ≤ L := hbn
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hfalse : ∀ᶠ (n : ℕ) in atTop,False := by
    filter_upwards [hmR.eventually (eventually_ge_atTop (32*(L+2))),
      hmR.eventually (eventually_ge_atTop (4*(twoRadius15 L+1))),
      hmR.eventually (eventually_ge_atTop (4*twoError15 L)),
      hmR.eventually (eventually_ge_atTop (4*twoRadius15 L*twoLogError15 L)),
      hmR.eventually (eventually_ge_atTop (4*twoCoeffError15 L)),
      hr.eventually (eventually_gt_nhds (by norm_num : (3/4:ℝ) < 1)),
      hr.eventually (eventually_lt_nhds (by norm_num : (1:ℝ) < 2)),
      hTl.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)),hU] with n h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact macro_two_finite_exclusion15 (d n) (e n) L hL h1 h2 h3 h4 h5 h6.le h7.le h9 h8.le
  obtain ⟨n,hn⟩ := hfalse.exists
  exact hn

-- The macro compactness argument has exactly one possible non-strict
-- case.  It is discharged by the quantitative two-root lemma above.
theorem macro_local_exclusion15 (d : ℕ → Counterexample12) (l : ℕ)
    (e : ∀ n,Fin l ↪ Fin (d n).m) (b : Fin l → ℂ) (K : ℝ)
    (hK : 1 ≤ K) (hlK : (l:ℝ) ≤ K)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop (𝓝 K))
    (hb : ∀ i,Tendsto (fun n => (d n).macroB15 (e n i)) atTop (𝓝 (b i)))
    (hes : ∀ R : ℝ,∀ᶠ n in atTop,∀ j : Fin (d n).m,
      j∉embeddingImage15 (e n) → R < ‖(d n).macroB15 j‖) : False := by
  classical
  obtain ⟨q,hq⟩ := local_Q_factors15 b
  by_cases h0 : l=0
  · subst l
    have hq' : (X:Polynomial ℂ)=X-C (q 0) := by
      simpa [targetPolynomial,Fin.prod_univ_zero,Fin.prod_univ_one,local_linear15] using hq
    have he := congrArg (Polynomial.eval 0) hq'
    have hq0 : q 0=0 := by simpa using he.symm
    apply macro_strict_root_exclusion15 d 0 e b K hm hk hb hes q hq 0
    rw [hq0,norm_zero]
    linarith only [hK]
  by_cases h1 : l=1
  · subst l
    by_cases hKe : K=1
    · subst K
      exact macro_two_limit_exclusion15 d e b hm hk hb
    · have hK' : 1 < K := lt_of_le_of_ne hK (Ne.symm hKe)
      have hq' : ((X-1)*(X-C (b 0)):Polynomial ℂ)+((X-1)*(X-C (b 0)):Polynomial ℂ).derivative =
          (X-C (q 0))*(X-C (q 1)) := by simpa [targetPolynomial,Fin.prod_univ_one,Fin.prod_univ_two] using hq
      rcases local_quadratic_bound15 (b 0) (q 0) (q 1) hq' with hq0 | hq1
      · exact macro_strict_root_exclusion15 d 1 e b K hm hk hb hes q hq 0 (hq0.trans_lt hK')
      · exact macro_strict_root_exclusion15 d 1 e b K hm hk hb hes q hq 1 (hq1.trans_lt hK')
  · have hd : 3 ≤ l+1 := by omega
    have hp : (targetPolynomial 1 b).natDegree=l+1 := target_natDegree _ _
    have hP : (targetPolynomial 1 b).eval 1=0 := target_eval_target9 _ _
    obtain ⟨i,hi⟩ := local_permanent_root15 (l+1) (targetPolynomial 1 b) q hd hp hP hq
    have hi' : ‖q i‖ < K := by push_cast at hi; linarith only [hi,hlK]
    exact macro_strict_root_exclusion15 d l e b K hm hk hb hes q hq i hi'

-- This is the proposition previously left as a hypothesis.  Here it is
-- proved from the actual normalized counterexample data and no extra
-- assumptions beyond the limits defining this scale.
theorem macro_scale_exclusion15 : MacroScaleExclusion15 := by
  intro d K hK hm hh hk
  obtain ⟨l,φ,hlK,hφ,e,b,hb,hes⟩ := macro_extract15 d K hm hk
  exact macro_local_exclusion15 (d ∘ φ) l e b K hK hlK
    (hm.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) hb hes

/-- Large-degree Gershgorin-disc conjecture. The threshold is existential. -/
theorem eventuallyGC15 : EventuallyGC := eventuallyGC_of_macro15 macro_scale_exclusion15

/-- Borcea's first variance bound for all sufficiently large degrees,
    in the labelled all-centres formulation defined in Borcea.Core. -/
theorem eventuallyBorcea15 : EventuallyBorcea := eventuallyGC_implies_eventuallyBorcea eventuallyGC15

/-- Expanded statement, to make the quantifiers and the absence of any
    conditional macro-scale hypothesis directly visible in the audit. -/
theorem large_degree_borcea15 : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ (a : ℂ) (y : Fin m → ℂ) (c : ℂ),
      ∃ w : ℂ, Critical a y w ∧ ‖w-a‖ ≤ totalBudget a y c/((m:ℝ)+1) := by
  obtain ⟨M,hM⟩ := eventuallyBorcea15
  exact ⟨M,fun m hm a y c => borceaAt_mean (hM m hm a y c)⟩

end
end Borcea

#print axioms Borcea.Counterexample12.root_budget15
#print axioms Borcea.Counterexample12.root_bound15
#print axioms Borcea.log_derivative_other15
#print axioms Borcea.critical_of_reciprocal15
#print axioms Borcea.Counterexample12.centre_identity15
#print axioms Borcea.Counterexample12.centre_gap_exact15
#print axioms Borcea.Counterexample12.farF_deriv15
#print axioms Borcea.Counterexample12.farF_critical15
#print axioms Borcea.Counterexample12.far_criterion15
#print axioms Borcea.Counterexample12.h_upper15
#print axioms Borcea.Counterexample12.k_lower15
#print axioms Borcea.nonnegative_subseq15
#print axioms Borcea.macro_k_ge_one15
#print axioms Borcea.counterexample_macro_subseq15
#print axioms Borcea.counterexample_of_failure15
#print axioms Borcea.unbounded_sequence15
#print axioms Borcea.eventuallyGC_of_macro15
#print axioms Borcea.eventuallyBorcea_of_macro15
#print axioms Borcea.quadratic_schur_inside15
#print axioms Borcea.quadratic_schur_outside15
#print axioms Borcea.quadratic_boundary_identity15
#print axioms Borcea.quadratic_boundary_exclusion15
#print axioms Borcea.sparsify_linear_form15
#print axioms Borcea.permanent_row_expansion15
#print axioms Borcea.permanent_concentrate_row15
#print axioms Borcea.permanent_sparsify15
#print axioms Borcea.local_linear15
#print axioms Borcea.local_quadratic15
#print axioms Borcea.local_quadratic_product15
#print axioms Borcea.local_quadratic_bound15

#print axioms Borcea.mem_moved15
#print axioms Borcea.moved_image15
#print axioms Borcea.moved_empty15
#print axioms Borcea.permWeight_ne15
#print axioms Borcea.sparse_intersection15
#print axioms Borcea.sparse_minimal_dichotomy15
#print axioms Borcea.sparse_cycle_bijection15
#print axioms Borcea.sparse_cycle_factor15
#print axioms Borcea.sparse_perm_weight_lt15
#print axioms Borcea.permanent_sparse_nonzero15
#print axioms Borcea.permanent_strict_nonzero15
#print axioms Borcea.permanent_similarity15
#print axioms Borcea.permanent_weighted_nonzero15
#print axioms Borcea.reaches_replace_pivot15
#print axioms Borcea.substoch_nonneg15
#print axioms Borcea.substoch_step_le15
#print axioms Borcea.substoch_antitone15
#print axioms Borcea.substoch_le_one15
#print axioms Borcea.substoch_deficit15
#print axioms Borcea.permanent_reachable_nonzero15
#print axioms Borcea.replaceOffdiag_expansion15
#print axioms Borcea.replaceOffdiag_nonzero15
#print axioms Borcea.zero_weighted_row_phase15
#print axioms Borcea.permanent_phase_concentrate15
#print axioms Borcea.mixed_diag15
#print axioms Borcea.mixed_budget15
#print axioms Borcea.mixed_concentrate15
#print axioms Borcea.mixed_star_reaches15
#print axioms Borcea.mixed_star_zero15
#print axioms Borcea.concentrated_perm_step15
#print axioms Borcea.concentrated_permanent_two_terms15
#print axioms Borcea.pair_cycle_permanent15
#print axioms Borcea.triple_cycle_permanent15
#print axioms Borcea.mixed_pair_zero15
#print axioms Borcea.mixed_triple_zero15
#print axioms Borcea.permanent_dense_nonzero_fin15
#print axioms Borcea.permanent_diagPlusOnes_nonzero15
#print axioms Borcea.circle_integral_one_pole15
#print axioms Borcea.circle_integral_finset_sum15
#print axioms Borcea.pole_continuousOn_sphere15
#print axioms Borcea.circle_integral_resolvent15
#print axioms Borcea.resolvent_continuousOn_sphere15
#print axioms Borcea.circle_moment_difference15
#print axioms Borcea.circleMoment_zero15
#print axioms Borcea.circle_count_difference15
#print axioms Borcea.logderivative_perturbation15
#print axioms Borcea.quadratic_coeff_from_moments15
#print axioms Borcea.localP2_deriv15
#print axioms Borcea.localQ0_deriv15
#print axioms Borcea.localQ0_identity15
#print axioms Borcea.farCorrection_deriv15
#print axioms Borcea.local_two_equation15
#print axioms Borcea.macro_far_denominator15
#print axioms Borcea.farCorrection_bounds15
#print axioms Borcea.localP2_bounds15
#print axioms Borcea.local_two_error_bounds15
#print axioms Borcea.small_far_reciprocal15

#print axioms Borcea.perm_fix_count15
#print axioms Borcea.permanent_subset_expansion15
#print axioms Borcea.compl_card15
#print axioms Borcea.factorialMoment_sum15
#print axioms Borcea.factorialMoment_monomial15
#print axioms Borcea.factorialMoment_sub_derivative15
#print axioms Borcea.permanent_factorialMoment15
#print axioms Borcea.monic_factor15
#print axioms Borcea.local_permanent_zero15
#print axioms Borcea.local_permanent_root15
#print axioms Borcea.Counterexample12.macroY_budget15
#print axioms Borcea.Counterexample12.macroB_identity15
#print axioms Borcea.Counterexample12.macroY_identity15
#print axioms Borcea.Counterexample12.macro_target15
#print axioms Borcea.Counterexample12.macro_excluded15
#print axioms Borcea.Counterexample12.macro_factor15
#print axioms Borcea.embeddingImage_mem15
#print axioms Borcea.sum_embedding_split15
#print axioms Borcea.prod_embedding_split15
#print axioms Borcea.card_embedding_compl15
#print axioms Borcea.extend_embedding15
#print axioms Borcea.macro_selected_Y_limit15
#print axioms Borcea.localSelection_zero15
#print axioms Borcea.localSelection_bound15
#print axioms Borcea.localSelection_extend15
#print axioms Borcea.macro_extract15
#print axioms Borcea.resolvent_deriv15
#print axioms Borcea.far_resolvent_uniform15
#print axioms Borcea.macro_far_limits15
#print axioms Borcea.log_derivative_fin15
#print axioms Borcea.macroLocal_hasDeriv15
#print axioms Borcea.macroLocal_factor15
#print axioms Borcea.macroLocal_nonzero15
#print axioms Borcea.macroLocal_logderivative15
#print axioms Borcea.target_eval_limits15
#print axioms Borcea.compact_circle_uniform15
#print axioms Borcea.macro_local_moving_limit15
#print axioms Borcea.positive_radius_avoiding15
#print axioms Borcea.macro_strict_root_exclusion15
#print axioms Borcea.rational_factor_log15
#print axioms Borcea.localQ0_factors15
#print axioms Borcea.quadratic_root_bound15
#print axioms Borcea.macro_two_finite_exclusion15
#print axioms Borcea.monic_add_derivative15
#print axioms Borcea.local_Q_factors15
#print axioms Borcea.macro_two_limit_exclusion15
#print axioms Borcea.macro_local_exclusion15
#print axioms Borcea.macro_scale_exclusion15
#print axioms Borcea.eventuallyGC15
#print axioms Borcea.eventuallyBorcea15
#print axioms Borcea.large_degree_borcea15
