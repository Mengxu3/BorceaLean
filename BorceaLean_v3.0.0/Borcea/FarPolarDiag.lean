import Borcea.FarPolar

/-! The diagonal and a scaled polar derivative with a target value. -/
open Polynomial Finset Borcea.Small
namespace Borcea.Far
noncomputable section

private theorem beta_eval (h j : ℕ) :
    ((h:ℂ)+1)*(∫ t in (0:ℝ)..1, (t:ℂ)^j*(1-(t:ℂ))^h) =
      ((h+1+j).choose j:ℂ)⁻¹ := by
  have hb := Complex.betaIntegral_eval_nat_add_one_right (u := (j:ℂ)+1)
      (by simp; positivity) h
  simp only [Complex.betaIntegral,add_sub_cancel_right,Complex.cpow_natCast] at hb
  have hp : ∏ i ∈ range (h+1), ((j:ℂ)+1+i) = ((j+1).ascFactorial (h+1):ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  rw [hb,hp,Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.add_comm j (h+1),Nat.choose_symm_add,Nat.factorial_succ]
  push_cast
  have hk : ((h+1+j).choose j:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ h+1+j)).ne'
  have hj : (h.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos h).ne'
  have hm : (h:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
  field_simp

def weight (h : ℕ) (t : ℝ) := ((h:ℂ)+1)*(1-(t:ℂ))^h

theorem diag_integral (h k : ℕ) (z : ℂ) :
    (diag h k).eval z = J (weight h) k z := by
  let g (j : ℕ) (t : ℝ) := ((-1:ℂ)^j * k.choose j * z^j) *
    (((h:ℂ)+1) * ((t:ℂ)^j * (1-(t:ℂ))^h))
  have he (t : ℝ) : weight h t * (1-z*(t:ℂ))^k = ∑ j ∈ range (k+1), g j t := by
    rw [show 1-z*(t:ℂ) = (-1)*z*(t:ℂ)+1 by ring,add_pow,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g,weight, one_pow,mul_pow]
    ring
  rw [diag_eval,J]
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f := g)
    (fun j _ => Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold b g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,beta_eval,div_eq_mul_inv]
  ring

theorem B_diag (h k : ℕ) (z : ℂ) :
    B h (fun _ : Fin k => z) = (diag h k).eval z := by
  rw [diag_integral,B,J,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp [weight,mul_assoc,mul_comm z (t:ℂ)]

@[simp] theorem B_empty (h : ℕ) (z : Fin 0 → ℂ) : B h z = 1 := by
  rw [show z = fun _ => (0:ℂ) by ext i; exact Fin.elim0 i,B_diag,diag_eval]
  simp

private theorem shifted_polar {A : ℝ → ℂ} (hA : Continuous A) (k : ℕ)
    {f : Polynomial ℂ} {r c : ℂ}
    (he : ∀ z : ℂ, f.eval z = J A (k+1) (r*z) - c) (u z : ℂ) :
    ((k:ℂ)+1)*f.eval z + (u-z)*f.derivative.eval z =
      J (fun t => ((k:ℂ)+1)*A t*(1-r*u*(t:ℂ))) k (r*z) - ((k:ℂ)+1)*c := by
  have hd : HasDerivAt (fun z => J A (k+1) (r*z)-c) (f.derivative.eval z) z := by
    rw [← funext he]
    exact f.hasDerivAt z
  have hf : HasDerivAt (fun x => r*x) r z := by simpa using (hasDerivAt_id' z).const_mul r
  have hh := ((J_deriv hA k (r*z)).comp z hf).sub_const c
  have hg : J (fun t => ((k:ℂ)+1)*A t*(1-r*u*(t:ℂ))) k (r*z) =
      ((k:ℂ)+1)*J A k (r*z) - (((k:ℂ)+1)*r*u)*J (fun t => A t*(t:ℂ)) k (r*z) := by
    unfold J
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he,hd.unique hh,J_succ hA,hg]
  ring

/-- A target outside the open-disk diagonal image is also avoided
when the variables are chosen separately in the disk. -/
theorem polar_avoid {k : ℕ} {A : ℝ → ℂ} (hA : Continuous A)
    {f : Polynomial ℂ} {r c : ℂ} (hd : f.natDegree ≤ k)
    (he : ∀ z, f.eval z = J A k (r*z)-c)
    (hf : ∀ z, ‖z‖ < 1 → f.eval z ≠ 0) (q : Fin k → ℂ) (hq : ∀ i, ‖q i‖ < 1) :
    (∫ t in (0:ℝ)..1, A t * ∏ i, (1-r*q i*(t:ℂ))) ≠ c := by
  induction k generalizing A f c with
  | zero =>
    have h := hf 0 (by simp)
    rw [he] at h
    simpa [J] using (sub_ne_zero.mp h)
  | succ k ih =>
    let u := q 0
    let g := C (((k+1:ℕ):ℂ))*f + (C u-X)*f.derivative
    let D := fun t : ℝ => ((k:ℂ)+1)*A t*(1-r*u*(t:ℂ))
    have hb : Continuous D := by unfold D; fun_prop
    have hd' : g.natDegree ≤ k := polar_degree (Nat.succ_pos k) hd u
    have he' (z : ℂ) : g.eval z = J D k (r*z) - ((k:ℂ)+1)*c := by
      simpa [g,D] using shifted_polar hA k he u z
    have hf' (z : ℂ) (hz : ‖z‖ < 1) : g.eval z ≠ 0 := by
      simpa [g] using polar_step (Nat.succ_pos k) hd hf u (hq 0) z hz
    have h := ih hb hd' he' hf' (fun j => q j.succ) (fun j => hq j.succ)
    intro hbad
    apply h
    rw [← hbad,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [D,u]
    rw [Fin.prod_univ_succ]
    ring

private theorem enlarge {p : Polynomial ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ z : ℂ, ‖z‖ ≤ r → p.eval z ≠ 0) :
    ∃ R : ℝ, r < R ∧ ∀ z : ℂ, ‖z‖ < R → p.eval z ≠ 0 := by
  classical
  have hp : p ≠ 0 := by
    intro he
    exact hn 0 (by simpa using hr) (by simp [he])
  have hm (z : ℂ) (he : p.eval z = 0) : z ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he)
  by_cases h : p.roots.toFinset.Nonempty
  · obtain ⟨w,hw,hw'⟩ := Finset.exists_min_image _ norm h
    have he : p.eval w = 0 := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hw)
    exact ⟨‖w‖, lt_of_not_ge (fun h => hn w h he), fun z hz e => hz.not_ge (hw' z (hm z e))⟩
  · exact ⟨r+1, by linarith, fun z _ e => h ⟨z,hm z e⟩⟩

/-- Coincidence on closed disks. The target and the weight can include
any arguments that have already been fixed. -/
theorem weighted_coincidence {k : ℕ} {r : ℝ} (z : Fin k → ℂ)
    (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r)
    {A : ℝ → ℂ} (hA : Continuous A) {P : Polynomial ℂ} (hP : P.natDegree ≤ k)
    (hJ : ∀ w, P.eval w = J A k w) {c : ℂ}
    (ht : (∫ t in (0:ℝ)..1, A t * ∏ i, (1-z i*(t:ℂ))) = c) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ P.eval w = c := by
  by_contra! hne
  let p := P - C (c)
  have hn (w : ℂ) (hw : ‖w‖ ≤ r) : p.eval w ≠ 0 := by
    rw [show p = P - C (c) from rfl,eval_sub,eval_C]
    exact sub_ne_zero.mpr (hne w hw)
  obtain ⟨R,hR,hp⟩ := enlarge hr hn
  have hR' := hr.trans_lt hR
  let f := p.comp (C (R:ℂ)*X)
  let q := fun i => z i / (R:ℂ)
  have hq (i) : ‖q i‖ < 1 := by
    unfold q
    rw [norm_div,Complex.norm_of_nonneg hR'.le,div_lt_one hR']
    exact (hz i).trans_lt hR
  have hd : f.natDegree ≤ k := by
    have ha : p.natDegree ≤ k :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hP) (by simp))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul ha (natDegree_C_mul_le _ _)).trans (by simp))
  have he (w : ℂ) : f.eval w = J A k ((R:ℂ)*w)-c := by
    simp only [f,eval_comp,p,eval_sub,eval_C,eval_X,eval_mul,hJ]
  have hf (w : ℂ) (hw : ‖w‖ < 1) : f.eval w ≠ 0 := by
    simp only [f,eval_comp,eval_mul,eval_C,eval_X]
    apply hp
    rw [norm_mul,Complex.norm_of_nonneg hR'.le]
    exact mul_lt_of_lt_one_right hR' hw
  apply polar_avoid hA hd he hf q hq
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro t _
  have h₁ (i : Fin k) : (R:ℂ)*q i = z i :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR'.ne')
  simp only [h₁]

theorem coincidence {h k : ℕ} {r : ℝ} (z : Fin k → ℂ) (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ (diag h k).eval w = B h z := by
  refine weighted_coincidence z hr hz (A := weight h)
    (by unfold weight; fun_prop) (diag_degree _ _) (diag_integral _ _) ?_
  rw [B,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [weight,mul_comm (t:ℂ),mul_assoc]

theorem lower {h k : ℕ} {r L : ℝ} (z : Fin k → ℂ) (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r)
    (hb : ∀ w : ℂ, ‖w‖ ≤ r → L ≤ ‖(diag h k).eval w‖) : L ≤ ‖B h z‖ := by
  obtain ⟨w,hw,he⟩ := coincidence (h := h) z hr hz
  exact (hb w hw).trans_eq (congrArg norm he)

end
end Borcea.Far
