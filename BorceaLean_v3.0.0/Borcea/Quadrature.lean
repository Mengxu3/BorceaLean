import Borcea.Derivative

open Polynomial MeasureTheory

namespace Borcea
noncomputable section

/-! ## Certified lower quadrature

The sign needed in the primitive argument is one-sided. We prove the
Simpson and trapezoid bounds using the fundamental theorem of calculus
and explicit kernels of fixed sign. The bounds apply to the actual
integrand, with lower bounds at the nodes treated separately.
-/

variable {a h B : ℝ} {F f f₁ f₂ f₃ f₄ : ℝ → ℝ}

private theorem quad_increasing {g g' : ℝ → ℝ} (hh : 0 ≤ h)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Set.Icc 0 h, 0 ≤ g' x) :
    g 0 ≤ g h := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hm : MonotoneOn g (Set.Icc 0 h) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
      (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => hn x (interior_subset hx))
  exact hm (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh

private theorem quad_primitive (a : ℝ) (hf : ∀ x, HasDerivAt f (f₁ x) x) (t : ℝ) :
    HasDerivAt (fun b => ∫ x in a..b, f x) (f t) t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- On a half-panel, the fourth-order kernel is x³(3x−4h)/72.
The two odd derivatives of a reflected sum vanish at the midpoint. -/
private theorem quad_simpson_half (hh : 0 ≤ h)
    (hF : ∀ x, HasDerivAt F (f x) x) (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x) (hm₁ : f₁ h = 0) (hm₃ : f₃ h = 0)
    (hb : ∀ x ∈ Set.Icc 0 h, f₄ x ≤ B) :
    h / 3 * (f 0 + 2 * f h) - h ^ 5 / 180 * B ≤ F h - F 0 := by
  let G (x : ℝ) := F x + (h/3 - x) * f x + (x^2/2 - h*x/3) * f₁ x +
      (h*x^2/6 - x^3/6) * f₂ x + (x^4/24 - h*x^3/18) * f₃ x -
      B * (x^5/120 - h*x^4/72)
  let G' (x : ℝ) := (x^3 * (3*x - 4*h)/72) * (f₄ x - B)
  have hg (x : ℝ) : HasDerivAt G (G' x) x := by
    have t := hasDerivAt_id' x
    have d₀ := (t.const_sub (h/3)).mul (hf x)
    have d₁ := (((t.pow 2).div_const 2).sub ((t.const_mul h).div_const 3)).mul (h₁ x)
    have d₂ := ((((t.pow 2).const_mul h).div_const 6).sub ((t.pow 3).div_const 6)).mul (h₂ x)
    have d₃ := (((t.pow 4).div_const 24).sub (((t.pow 3).const_mul h).div_const 18)).mul (h₃ x)
    have d₄ := (((t.pow 5).div_const 120).sub (((t.pow 4).const_mul h).div_const 72)).const_mul B
    have d := (((((hF x).add d₀).add d₁).add d₂).add d₃).sub d₄
    unfold G G'
    convert d using 1
    norm_num
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Icc 0 h) : 0 ≤ G' x := by
    have hx0 := hx.1
    unfold G'
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (hb x hx))
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2])
  have he := quad_increasing hh hg hn
  simp only [G, hm₁, hm₃] at he
  linarith

/-- One Simpson panel of width 2h. A one-sided fourth derivative bound
suffices for this direction. -/
theorem simpson_lower (a : ℝ) (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hb : ∀ x ∈ Set.Icc a (a + 2*h), f₄ x ≤ B) :
    h / 3 * (f a + 4 * f (a+h) + f (a+2*h)) - h ^ 5 / 90 * B ≤
      ∫ x in a..(a + 2*h), f x := by
  let b := a + 2*h
  let I (t : ℝ) := ∫ x in a..t, f x
  have hi (x : ℝ) : HasDerivAt (fun t => I (a+t) - I (b-t)) (f (a+x) + f (b-x)) x := by
    simpa only [sub_neg_eq_add, I] using
      ((quad_primitive a hf (a+x)).comp_const_add a x).sub
        ((quad_primitive a hf (b-x)).comp_const_sub b x)
  have d₀ (x : ℝ) : HasDerivAt (fun t => f (a+t) + f (b-t)) (f₁ (a+x) - f₁ (b-x)) x := by
    simpa only [sub_eq_add_neg] using
      ((hf _).comp_const_add a x).add ((hf _).comp_const_sub b x)
  have d₁ (x : ℝ) : HasDerivAt (fun t => f₁ (a+t) - f₁ (b-t)) (f₂ (a+x) + f₂ (b-x)) x := by
    simpa only [sub_neg_eq_add] using
      ((h₁ _).comp_const_add a x).sub ((h₁ _).comp_const_sub b x)
  have d₂ (x : ℝ) : HasDerivAt (fun t => f₂ (a+t) + f₂ (b-t)) (f₃ (a+x) - f₃ (b-x)) x := by
    simpa only [sub_eq_add_neg] using
      ((h₂ _).comp_const_add a x).add ((h₂ _).comp_const_sub b x)
  have d₃ (x : ℝ) : HasDerivAt (fun t => f₃ (a+t) - f₃ (b-t)) (f₄ (a+x) + f₄ (b-x)) x := by
    simpa only [sub_neg_eq_add] using
      ((h₃ _).comp_const_add a x).sub ((h₃ _).comp_const_sub b x)
  have hmid : b-h = a+h := by unfold b; ring
  have hm₁ : f₁ (a+h) - f₁ (b-h) = 0 := by rw [hmid, sub_self]
  have hm₃ : f₃ (a+h) - f₃ (b-h) = 0 := by rw [hmid, sub_self]
  have hn (x : ℝ) (hx : x ∈ Set.Icc 0 h) : f₄ (a+x) + f₄ (b-x) ≤ B+B := by
    apply add_le_add (hb _ _) (hb _ _) <;> simp only [Set.mem_Icc, b] <;> constructor <;> linarith [hx.1, hx.2]
  have he := quad_simpson_half hh hi d₀ d₁ d₂ d₃ hm₁ hm₃ hn
  simp only [hmid, add_zero, sub_zero, sub_self, I, intervalIntegral.integral_same] at he
  unfold b at he
  linarith

/-- One trapezoid of width h. -/
theorem trapezoid_lower (a : ℝ) (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hb : ∀ x ∈ Set.Icc a (a+h), f₂ x ≤ B) :
    h / 2 * (f a + f (a+h)) - h ^ 3 / 12 * B ≤ ∫ x in a..(a+h), f x := by
  let G (x : ℝ) := (∫ t in a..(a+x), f t) + (h/2 - x) * f (a+x) +
      (x^2/2 - h*x/2) * f₁ (a+x) - B * (x^3/6 - h*x^2/4)
  let G' (x : ℝ) := x * (x-h) / 2 * (f₂ (a+x) - B)
  have hg (x : ℝ) : HasDerivAt G (G' x) x := by
    have t := hasDerivAt_id' x
    have di := (quad_primitive a hf (a+x)).comp_const_add a x
    have d₀ := (t.const_sub (h/2)).mul ((hf _).comp_const_add a x)
    have d₁ := (((t.pow 2).div_const 2).sub ((t.const_mul h).div_const 2)).mul
      ((h₁ _).comp_const_add a x)
    have d₂ := (((t.pow 3).div_const 6).sub (((t.pow 2).const_mul h).div_const 4)).const_mul B
    unfold G G'
    convert ((di.add d₀).add d₁).sub d₂ using 1
    norm_num
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Icc 0 h) : 0 ≤ G' x := by
    unfold G'
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr hx.2)) (by norm_num)
    · exact sub_nonpos.mpr (hb (a+x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have he := quad_increasing hh hg hn
  simp only [G, add_zero, intervalIntegral.integral_same] at he
  linarith

/-- The last, possibly incomplete interval. Only an upper bound τ on
its length and a lower bound v on the left value are needed. -/
theorem quadrature_tail {v τ : ℝ} (a : ℝ) (hh : 0 ≤ h) (ht : h ≤ τ) (hB : 0 ≤ B)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hv : v ≤ f a)
    (hb : ∀ x ∈ Set.Icc a (a+h), -B ≤ f₁ x) :
    min 0 (τ*v - B*τ^2/2) ≤ ∫ x in a..(a+h), f x := by
  let G (x : ℝ) := (∫ t in a..(a+x), f t) + (h-x) * f (a+x) + B * (h*x - x^2/2)
  let G' (x : ℝ) := (h-x) * (f₁ (a+x) + B)
  have hg (x : ℝ) : HasDerivAt G (G' x) x := by
    have t := hasDerivAt_id' x
    have di := (quad_primitive a hf (a+x)).comp_const_add a x
    have d₀ := (t.const_sub h).mul ((hf _).comp_const_add a x)
    have d₁ := ((t.const_mul h).sub ((t.pow 2).div_const 2)).const_mul B
    unfold G G'
    convert (di.add d₀).add d₁ using 1
    norm_num
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Icc 0 h) : 0 ≤ G' x := by
    apply mul_nonneg (sub_nonneg.mpr hx.2)
    linarith [hb (a+x) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have he := quad_increasing hh hg hn
  simp only [G, add_zero, intervalIntegral.integral_same] at he
  have hl : h*v - B*h^2/2 ≤ ∫ x in a..(a+h), f x := by
    linarith [mul_le_mul_of_nonneg_left hv hh]
  refine le_trans ?_ hl
  rcases le_total (B*h/2) v with hv'|hv'
  · refine (min_le_left _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hv' hh]
  · refine (min_le_right _ _).trans ?_
    have hh' : 0 ≤ B*τ/2 := by have := hh.trans ht; positivity
    linarith [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ B*τ/2 + B*h/2 - v by linarith)]

/-- Two-sided error for a single panel, also used for the auxiliary
rational integral. In terms of the width 2h, the constant is 1/2880. -/
theorem simpson_error (a : ℝ) (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hb : ∀ x ∈ Set.Icc a (a + 2*h), |f₄ x| ≤ B) :
    |(∫ x in a..(a + 2*h), f x) - h / 3 * (f a + 4 * f (a+h) + f (a+2*h))| ≤
      (2*h)^5 / 2880 * B := by
  have hl := simpson_lower a hh hf h₁ h₂ h₃ (fun x hx => (le_abs_self _).trans (hb x hx))
  have hu := simpson_lower a hh (fun x => (hf x).fun_neg) (fun x => (h₁ x).fun_neg)
    (fun x => (h₂ x).fun_neg) (fun x => (h₃ x).fun_neg)
    (fun x hx => (neg_le_abs _).trans (hb x hx))
  rw [intervalIntegral.integral_neg] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {s N : ℕ} {v : ℕ → ℝ} {b τ B₁ B₂ B₄ : ℝ}

/-- N complete Simpson panels, with one error allowance per panel. -/
def simpsonSum (h : ℝ) (N : ℕ) (v : ℕ → ℝ) (B : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, h/3 * (v (2*i) + 4 * v (2*i+1) + v (2*i+2))) -
    (2*N : ℕ) * h^5 / 180 * B

theorem composite_simpson_lower (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hb : ∀ x ∈ Set.Icc 0 ((2*N : ℕ)*h), f₄ x ≤ B)
    (hv : ∀ i ≤ 2*N, v i ≤ f (i*h)) :
    simpsonSum h N v B ≤ ∫ x in (0 : ℝ)..((2*N : ℕ)*h), f x := by
  induction N with
  | zero => simp [simpsonSum]
  | succ N ih =>
    let A := (2*N : ℕ) * h
    have he : (2*(N+1) : ℕ)*h = A + 2*h := by unfold A; push_cast; ring
    rw [he] at hb ⊢
    have ha : 0 ≤ A := by unfold A; positivity
    have hi := ih (fun x hx => hb x ⟨hx.1, hx.2.trans (by change A ≤ A + 2*h; linarith)⟩)
      (fun i hi => hv i (by omega))
    have hp := simpson_lower A hh hf h₁ h₂ h₃ (fun x hx => hb x ⟨ha.trans hx.1, hx.2⟩)
    have hv₀ : v (2*N) ≤ f A := hv _ (by omega)
    have hv₁ := hv (2*N+1) (by omega)
    have hv₂ := hv (2*N+2) (by omega)
    rw [show (2*N+1 : ℕ)*h = A+h by unfold A; push_cast; ring] at hv₁
    rw [show (2*N+2 : ℕ)*h = A+2*h by unfold A; push_cast; ring] at hv₂
    have hs : h/3 * (v (2*N) + 4*v (2*N+1) + v (2*N+2)) ≤
        h/3 * (f A + 4*f (A+h) + f (A+2*h)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 A)
      (hc.intervalIntegrable A (A+2*h))]
    change simpsonSum h N v B ≤ ∫ x in (0 : ℝ)..A, f x at hi
    unfold simpsonSum at hi ⊢
    rw [Finset.sum_range_succ]
    push_cast at hi ⊢
    linarith

/-- The lower estimate on the s complete steps, with a last trapezoid
exactly when one step is left over. -/
def quadratureSum (h : ℝ) (s : ℕ) (v : ℕ → ℝ) (B₂ B₄ : ℝ) : ℝ :=
  simpsonSum h (s/2) v B₄ +
    if s = 2*(s/2) then 0 else h/2 * (v (s-1) + v s) - h^3/12 * B₂

theorem quadrature_complete_lower (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hb₂ : ∀ x ∈ Set.Icc 0 (s*h), f₂ x ≤ B₂)
    (hb₄ : ∀ x ∈ Set.Icc 0 (s*h), f₄ x ≤ B₄)
    (hv : ∀ i ≤ s, v i ≤ f (i*h)) :
    quadratureSum h s v B₂ B₄ ≤ ∫ x in (0 : ℝ)..(s*h), f x := by
  have hen : 2*(s/2) ≤ s := by omega
  have he : (2*(s/2) : ℕ)*h ≤ s*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hen) hh
  have hi := composite_simpson_lower (N := s/2) hh hf h₁ h₂ h₃
    (fun x hx => hb₄ x ⟨hx.1, hx.2.trans he⟩) (fun i hi => hv i (hi.trans hen))
  unfold quadratureSum
  split_ifs with hs
  · rw [add_zero]
    rwa [← hs] at hi
  · let A := (2*(s/2) : ℕ)*h
    have hA : 0 ≤ A := by unfold A; positivity
    have he' : s*h = A+h := by
      have eq : (s : ℝ) = ((2*(s/2) : ℕ) : ℝ)+1 := by exact_mod_cast (show s = 2*(s/2)+1 by omega)
      unfold A
      rw [eq, add_mul, one_mul]
    have hp := trapezoid_lower A hh hf h₁
      (fun x hx => hb₂ x ⟨hA.trans hx.1, by rw [he']; exact hx.2⟩)
    have hl := hv (s-1) (by omega)
    rw [show s-1 = 2*(s/2) by omega] at hl
    have hr := hv s le_rfl
    rw [he'] at hr ⊢
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 A)
      (hc.intervalIntegrable A (A+h))]
    apply add_le_add hi
    apply le_trans _ hp
    exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add (by rwa [show s-1 = 2*(s/2) by omega]) hr) (by positivity)) le_rfl

/-- Complete and partial steps together. No regularity is assumed of the
node data v. They can be obtained by different methods at different nodes. -/
theorem quadrature_lower (hh : 0 ≤ h) (hlo : s*h ≤ b) (hhi : b ≤ s*h + τ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hB : 0 ≤ B₁) (hb₁ : ∀ x ∈ Set.Icc 0 b, -B₁ ≤ f₁ x)
    (hb₂ : ∀ x ∈ Set.Icc 0 b, f₂ x ≤ B₂) (hb₄ : ∀ x ∈ Set.Icc 0 b, f₄ x ≤ B₄)
    (hv : ∀ i ≤ s, v i ≤ f (i*h)) :
    quadratureSum h s v B₂ B₄ + min 0 (τ*v s - B₁*τ^2/2) ≤ ∫ x in (0 : ℝ)..b, f x := by
  have hi := quadrature_complete_lower hh hf h₁ h₂ h₃
    (fun x hx => hb₂ x ⟨hx.1, hx.2.trans hlo⟩)
    (fun x hx => hb₄ x ⟨hx.1, hx.2.trans hlo⟩) hv
  have he : s*h + (b-s*h) = b := by ring
  have ht := quadrature_tail (s*h) (sub_nonneg.mpr hlo) (show b-s*h ≤ τ by linarith)
    hB hf (hv s le_rfl) (fun x hx => hb₁ x ⟨(by positivity : 0 ≤ s*h).trans hx.1,
      by rw [← he]; exact hx.2⟩)
  rw [he] at ht
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s*h))
    (hc.intervalIntegrable (s*h) b)]
  exact add_le_add hi ht

section Projection

variable {m : ℕ} {w y : Fin m → ℂ}

/-- Real projections commute with differentiation for the polynomial L. -/
theorem primitive_projection_deriv (a : ℝ) (w : Fin m → ℂ) (c : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (c * iteratedDeriv k (endpointF9 a w) t).re)
      (c * iteratedDeriv (k+1) (endpointF9 a w) x).re x := by
  let p := ∏ j, (1 - X * C (reciprocal8 a w j))
  have he : endpointF9 a w = fun t : ℝ => p.eval (t : ℂ) := by
    funext t
    simp only [endpointF9, p, Polynomial.eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C]
  rw [he, iteratedDeriv_real_polynomial, iteratedDeriv_real_polynomial,
    Function.iterate_succ_apply']
  exact (((derivative^[k] p).hasDerivAt (x : ℂ)).const_mul c).real_of_complex

/-- A real lower bound for the integral from nodal data on any uniform
grid, with a bounded uncertainty τ in the last length. -/
theorem primitive_quadrature (hm : 4 ≤ m) (ha : 0 < a)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ))
    (hh : 0 ≤ h) (hlo : s*h ≤ b) (hhi : b ≤ s*h + τ) (hba : b ≤ a)
    {c : ℂ} (hc : ‖c‖ = 1) (hv : ∀ i ≤ s, v i ≤ (c * endpointF9 a w (i*h)).re) :
    quadratureSum h s v (m.descFactorial 2) (m.descFactorial 4) +
      min 0 (τ*v s - (m : ℝ)*τ^2/2) ≤
        ∫ x in (0 : ℝ)..b, (c * endpointF9 a w x).re := by
  have hd₀ (x : ℝ) : HasDerivAt (fun t => (c * endpointF9 a w t).re)
      (c * iteratedDeriv 1 (endpointF9 a w) x).re x := by
    simpa only [iteratedDeriv_zero] using primitive_projection_deriv a w c 0 x
  have hn (k : ℕ) (hk : k ≤ m) (x : ℝ) (hx : x ∈ Set.Icc 0 b) :
      |(c * iteratedDeriv k (endpointF9 a w) x).re| ≤ (m.descFactorial k : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hc, one_mul]
    exact primitive_derivative_bound ha hd hw hx.1 (hx.2.trans hba) hk
  have hl (x : ℝ) (hx : x ∈ Set.Icc 0 b) :
      -(m : ℝ) ≤ (c * iteratedDeriv 1 (endpointF9 a w) x).re := by
    simpa only [Nat.descFactorial_one] using (abs_le.mp (hn 1 (by omega) x hx)).1
  exact quadrature_lower hh hlo hhi hd₀ (primitive_projection_deriv a w c 1)
    (primitive_projection_deriv a w c 2) (primitive_projection_deriv a w c 3)
    (by positivity) hl (fun x hx => (abs_le.mp (hn 2 (by omega) x hx)).2)
    (fun x hx => (abs_le.mp (hn 4 hm x hx)).2) hv

/-- The finite comparison used in a box of the primitive argument.
Any strictly larger certified left side rules out this factorization. -/
theorem primitive_grid_comparison (hm : 4 ≤ m) (ha : 0 < a)
    (hf : CriticalFactorization (a : ℂ) y w)
    (hd : ∀ j, 1 ≤ ‖(a : ℂ) - w j‖) (hw : (∑ j, ‖w j‖) ≤ (m : ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hlo : s*h ≤ a-z) (hhi : a-z ≤ s*h + τ)
    (β : ℝ) (hv : ∀ i ≤ s, v i ≤
      (Complex.exp ((β : ℂ) * Complex.I) * endpointF9 a w (i*h)).re) :
    ((m : ℝ) + 1) * (quadratureSum h s v (m.descFactorial 2) (m.descFactorial 4) +
      min 0 (τ*v s - (m : ℝ)*τ^2/2)) ≤
        endpointPi9 a w * ‖(targetPolynomial (a : ℂ) y).eval (z : ℂ)‖ := by
  have hza : z ≤ a := sub_nonneg.mp ((by positivity : 0 ≤ s*h).trans hlo)
  have hi := primitive_quadrature hm ha hd hw hh hlo hhi (sub_le_self a hz)
    (Complex.norm_exp_ofReal_mul_I β) hv
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m : ℝ)+1)).trans
    (primitive_comparison hf hd hza β)

end Projection

end
end Borcea
