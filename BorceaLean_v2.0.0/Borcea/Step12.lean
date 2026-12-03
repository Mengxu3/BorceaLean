import Borcea.Step11

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace Borcea
set_option maxErrors 1000
noncomputable section

/-! Bounded positive scale: finite quantitative estimates replacing the weak
measure argument in the manuscript, and the algebraic core of stability.
This candidate includes proof scripts for the full integrated second-order remainder, relative logarithmic correction, asymptotic rigidity, and final bounded-scale exclusion.
UNCOMPILED candidate for Lean 4.24; no local Lean executable was available. The final theorem and the full dependency chain still require kernel verification. -/

-- A square-root deficit form of the elementary exponential bound.
theorem sqrt_deficit_exp12 (r : ℝ) (hr : 0 ≤ r) :
    r ≤ Real.exp (r - 1 - (Real.sqrt r - 1)^2) := by
  have hs := Real.sq_sqrt hr
  have h := Real.add_one_le_exp (Real.sqrt r - 1)
  have h' : Real.sqrt r ≤ Real.exp (Real.sqrt r - 1) := by linarith
  have h2 := mul_le_mul h' h' (Real.sqrt_nonneg r) (Real.exp_nonneg _)
  calc
    r = Real.sqrt r * Real.sqrt r := by nlinarith only [hs]
    _ ≤ Real.exp (Real.sqrt r - 1) * Real.exp (Real.sqrt r - 1) := h2
    _ = _ := by rw [← Real.exp_add]; congr 1; nlinarith only [hs]

-- The finite product estimate works even when some factors vanish.
theorem prod_exp_bound12 {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ Real.exp (b i)) :
    (∏ i, a i) ≤ Real.exp (∑ i, b i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => ha i) (fun i _ => hab i)

-- Polarization identity behind the quantitative replacement of strict Jensen.
theorem segment_norm_sq12 (z : ℂ) (t : ℝ) :
    ‖1 - (t:ℂ)*z‖^2 = (1-t) + t*‖1-z‖^2 - t*(1-t)*‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  ring

-- Uniform quantitative strict concavity on an interior segment.
-- L is a bound on the moduli of the endpoint factors.
theorem segment_exp_deficit12 (z : ℂ) (t η L : ℝ)
    (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ 1-η)
    (hL : 1 ≤ L) (hz : ‖1-z‖ ≤ L) :
    ‖1-(t:ℂ)*z‖ ≤ Real.exp
      (t*(‖1-z‖-1) - (η^3/(2*(L+2)^2))*‖z‖^2) := by
  let a : ℝ := ‖1-(t:ℂ)*z‖
  let b : ℝ := 1-t+t*‖1-z‖
  let r : ℝ := Real.sqrt a
  let d : ℝ := b-a
  let e : ℝ := (r-1)^2
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h1t : 0 ≤ 1-t := by linarith
  have ha0 : 0 ≤ a := norm_nonneg _
  have hab : a ≤ b := by
    dsimp [a,b]
    have he : 1-(t:ℂ)*z = ((1-t:ℝ):ℂ)+(t:ℂ)*(1-z) := by push_cast; ring
    rw [he]
    calc
      ‖((1-t:ℝ):ℂ)+(t:ℂ)*(1-z)‖ ≤ ‖((1-t:ℝ):ℂ)‖+‖(t:ℂ)*(1-z)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_of_nonneg h1t, Complex.norm_of_nonneg ht0]
  have hbL : b ≤ L := by
    dsimp [b]
    have h := mul_le_mul_of_nonneg_left hz ht0
    have h' := mul_nonneg h1t (show 0 ≤ L-1 by linarith)
    nlinarith only [h,h']
  have haL := hab.trans hbL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r^2 = a := Real.sq_sqrt ha0
  have hrL : r ≤ L+1 := by
    by_contra! hh
    have hm := mul_pos (show 0 < r-(L+1) by linarith) (show 0 < r+(L+1) by linarith)
    nlinarith only [hm, hrsq, haL, sq_nonneg L, hL]
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdL : d ≤ L := by dsimp [d]; linarith
  have he0 : 0 ≤ e := sq_nonneg _
  have hdsq : d^2 ≤ L*d := by nlinarith only [mul_nonneg hd0 (sub_nonneg.mpr hdL)]
  have hrplus : (r+1)^2 ≤ (L+2)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ L+2-(r+1) by linarith)
      (show 0 ≤ L+2+(r+1) by linarith)]
  have hasq : (a-1)^2 ≤ (L+2)^2*e := by
    have heq : (a-1)^2 = (r+1)^2*e := by rw [← hrsq]; dsimp [e]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hrplus he0
  have hbsq : (b-1)^2 ≤ 2*L*d+2*(L+2)^2*e := by
    have heq : b-1 = d+(a-1) := by dsimp [d]; ring
    rw [heq]
    nlinarith only [hdsq,hasq,sq_nonneg (d-(a-1))]
  have hdiff : b^2-a^2 ≤ 2*L*d := by
    have h := mul_le_mul_of_nonneg_left (show b+a ≤ 2*L by linarith) hd0
    dsimp [d] at h ⊢
    nlinarith only [h]
  have hdiff0 : 0 ≤ b^2-a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]
  have hseg : t^2*(1-t)*‖z‖^2 = t*(b^2-a^2)+(1-t)*(b-1)^2 := by
    dsimp [a,b]
    rw [segment_norm_sq12]
    ring
  have hupper : t^2*(1-t)*‖z‖^2 ≤ 4*L*d+2*(L+2)^2*e := by
    rw [hseg]
    have h₁ := mul_le_mul_of_nonneg_right ht1 hdiff0
    have h₂ := mul_le_mul_of_nonneg_right (show 1-t ≤ 1 by linarith) (sq_nonneg (b-1))
    nlinarith only [h₁,h₂,hdiff,hbsq]
  have hηsq : η^2 ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+η by linarith)]
  have hηcube : η^3 ≤ t^2*(1-t) := by
    calc
      η^3 = η^2*η := by ring
      _ ≤ t^2*η := mul_le_mul_of_nonneg_right hηsq hη.le
      _ ≤ t^2*(1-t) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
  have hlow := mul_le_mul_of_nonneg_right hηcube (sq_nonneg ‖z‖)
  have hcoef : 4*L ≤ 2*(L+2)^2 := by nlinarith only [sq_nonneg L,hL]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef hd0
  have hgap : η^3*‖z‖^2 ≤ 2*(L+2)^2*(d+e) := by
    nlinarith only [hlow,hupper,hcoef']
  have hc : 0 < 2*(L+2)^2 := by positivity
  have hgap' : (η^3/(2*(L+2)^2))*‖z‖^2 ≤ d+e := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hc).2
    nlinarith only [hgap]
  have heq : d+e = b+1-2*r := by dsimp [d,e]; nlinarith only [hrsq]
  have haexp := sqrt_deficit_exp12 a ha0
  apply haexp.trans
  apply Real.exp_le_exp.mpr
  change a-1-(r-1)^2 ≤ _
  rw [heq] at hgap'
  dsimp [b] at hgap'
  nlinarith only [hgap',hrsq]

-- A global product bound on the middle part of the endpoint interval.
theorem segment_product_decay12 {m : ℕ} (z : Fin m → ℂ) (t η L E S : ℝ)
    (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ 1-η) (hL : 1 ≤ L)
    (hz : ∀ j, ‖1-z j‖ ≤ L)
    (hb : (∑ j, ‖1-z j‖) ≤ (m:ℝ)+E)
    (hs : S ≤ ∑ j, ‖z j‖^2) :
    ‖arrayF10 z t‖ ≤ Real.exp (t*E-(η^3/(2*(L+2)^2))*S) := by
  let c := η^3/(2*(L+2)^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  unfold arrayF10
  rw [norm_prod]
  refine (prod_exp_bound12 (fun j => ‖1-(t:ℂ)*z j‖)
    (fun j => t*(‖1-z j‖-1)-c*‖z j‖^2) (fun _ => norm_nonneg _) ?_).trans ?_
  · intro j
    exact segment_exp_deficit12 (z j) t η L hη ht ht' hL (hz j)
  · apply Real.exp_le_exp.mpr
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ t by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hs hc
    nlinarith only [h₁,h₂]

-- Elementary alternative to tightness/truncation of 1/|q| near zero.
-- With mean inverse radius at most L, the mean square reciprocal is
-- at least 1/(8 L^2). The proof does not require any measure theory.
theorem reciprocal_second_budget12 {m : ℕ} (r : Fin m → ℝ) (L : ℝ)
    (hL : 0 < L) (hr : ∀ j, 0 < r j)
    (hb : (∑ j, r j) ≤ (m:ℝ)*L) :
    (m:ℝ)/2 ≤ (2*L)^2*(∑ j, (r j)⁻¹ ^ 2) := by
  have hpoint (j : Fin m) : 1 ≤ r j/(2*L)+(2*L)^2*(r j)⁻¹ ^ 2 := by
    by_cases hj : 2*L ≤ r j
    · have h : 1 ≤ r j / (2*L) := by
        apply (le_div_iff₀ (show 0 < 2*L by positivity)).2
        simpa only [one_mul] using hj
      have h' : 0 ≤ (2*L)^2*(r j)⁻¹ ^ 2 := by positivity
      linarith
    · have h : 1 ≤ (2*L)*(r j)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ (hr j)).2
        linarith
      have h' := mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 2*L*(r j)⁻¹)
      have h'' : 0 ≤ r j/(2*L) := div_nonneg (hr j).le (by positivity)
      nlinarith only [h',h'']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hdiv := (div_le_div_iff_of_pos_right (show 0 < 2*L by positivity)).2 hb
  have he : (m:ℝ)*L/(2*L) = (m:ℝ)/2 := by field_simp [hL.ne']
  rw [he] at hdiv
  linarith only [hsum,hdiv]

-- Transfer the middle-interval bound to the actual reciprocal factors.
-- It is uniform in m, h and w whenever 0<Hlo<=h<=Hhi.
theorem reciprocal_middle_decay12 {m : ℕ} (hm : 0 < m) (h Hlo Hhi x η : ℝ)
    (w : Fin m → ℂ) (hlo : 0 < Hlo) (hhlo : Hlo ≤ h) (hhhi : h ≤ Hhi)
    (hη : 0 < η) (hx : η ≤ x/h) (hx' : x/h ≤ 1-η)
    (hex : ∀ j, 1 < ‖(h:ℂ)-w j‖)
    (hb : (∑ j, ‖w j‖) ≤ (m:ℝ)+h) :
    ‖endpointF9 h w x‖ ≤ Real.exp (Hhi-
      (η^3/(2*(Hhi+3)^2))*(Hlo^2*((m:ℝ)/2)/(2*(1+2*Hhi))^2)) := by
  let q := reciprocal8 h w
  let z : Fin m → ℂ := fun j => (h:ℂ)*q j
  let L := 1+2*Hhi
  have hh : 0 < h := lt_of_lt_of_le hlo hhlo
  have hH : 0 < Hhi := hh.trans_le hhhi
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hL : 0 < L := by dsimp [L]; positivity
  have hq : ∀ j, ‖q j‖ ≤ 1 := fun j => (reciprocal_norm_lt_one8 h w hex j).le
  have hz (j : Fin m) : ‖1-z j‖ ≤ ‖w j‖ := by
    have heq : 1-z j = -(w j*q j) := by
      change 1-(h:ℂ)*reciprocal8 h w j = -(w j*reciprocal8 h w j)
      rw [reciprocal_linear_identity8 h w hex j]
      ring
    rw [heq,norm_neg,norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hq j) (norm_nonneg (w j))
  have hzbound (j : Fin m) : ‖1-z j‖ ≤ Hhi+1 := by
    calc
      ‖1-z j‖ ≤ ‖(1:ℂ)‖+‖z j‖ := norm_sub_le _ _
      _ = 1+h*‖q j‖ := by
        change ‖(1:ℂ)‖ + ‖(h:ℂ)*q j‖ = 1+h*‖q j‖
        rw [norm_one, norm_mul, Complex.norm_of_nonneg hh.le]
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left (hq j) hh.le
        linarith
  have hzsum : (∑ j, ‖1-z j‖) ≤ (m:ℝ)+h :=
    (Finset.sum_le_sum (fun j _ => hz j)).trans hb
  let r : Fin m → ℝ := fun j => ‖(h:ℂ)-w j‖
  have hr (j : Fin m) : 0 < r j := by dsimp [r]; linarith [hex j]
  have hrsum : (∑ j, r j) ≤ (m:ℝ)*L := by
    have he : (∑ j, r j) ≤ ∑ j, (h+‖w j‖) := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [r]
      simpa only [Complex.norm_of_nonneg hh.le] using norm_sub_le (h:ℂ) (w j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at he
    have hmul := mul_le_mul_of_nonneg_left hhhi (show 0 ≤ (m:ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hmR hH.le
    dsimp [L]
    nlinarith only [he,hb,hmul,hmul',hhhi]
  have hs := reciprocal_second_budget12 r L hL hr hrsum
  have hqeq (j : Fin m) : ‖q j‖ = (r j)⁻¹ := by simp [q,r,reciprocal8,norm_inv]
  have hqsum : (∑ j, (r j)⁻¹ ^ 2) = ∑ j, ‖q j‖^2 := by simp only [hqeq]
  rw [hqsum] at hs
  have hqs : (m:ℝ)/2/(2*L)^2 ≤ ∑ j, ‖q j‖^2 := by
    apply (div_le_iff₀ (show 0 < (2*L)^2 by positivity)).2
    simpa only [mul_comm] using hs
  have hzs : (∑ j, ‖z j‖^2) = h^2*(∑ j, ‖q j‖^2) := by
    simp only [z,norm_mul,Complex.norm_of_nonneg hh.le,mul_pow,Finset.mul_sum]
  have hsq : Hlo^2 ≤ h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhlo) (show 0 ≤ h+Hlo by linarith)]
  have hS : Hlo^2*((m:ℝ)/2)/(2*L)^2 ≤ ∑ j, ‖z j‖^2 := by
    rw [hzs, mul_div_assoc]
    have hnn : 0 ≤ ∑ j, ‖q j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hqs (sq_nonneg Hlo)).trans
      (mul_le_mul_of_nonneg_right hsq hnn)
  have hF : endpointF9 h w x = arrayF10 z (x/h) := by
    unfold endpointF9 arrayF10
    apply Finset.prod_congr rfl
    intro j _
    dsimp [z,q]
    push_cast
    congr 1
    field_simp [show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne'] <;> ring
  rw [hF]
  have hmid := segment_product_decay12 z (x/h) η (Hhi+1) h
    (Hlo^2*((m:ℝ)/2)/(2*L)^2) hη hx hx' (by linarith) hzbound hzsum hS
  refine hmid.trans ?_
  apply Real.exp_le_exp.mpr
  have hx1 : x/h ≤ 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hx1 hh.le
  dsimp [L] at *
  have he : Hhi+1+2 = Hhi+3 := by ring
  rw [he]
  linarith only [hmul,hhhi]

-- Uniform integrated tail on a compact subinterval of (0,h).
theorem reciprocal_middle_tail12 {m : ℕ} (hm : 0 < m) (h Hlo Hhi δ T η : ℝ)
    (w : Fin m → ℂ) (hlo : 0 < Hlo) (hhlo : Hlo ≤ h) (hhhi : h ≤ Hhi)
    (hη : 0 < η) (hδT : δ ≤ T) (hδ : η ≤ δ/h) (hT : T/h ≤ 1-η)
    (hex : ∀ j, 1 < ‖(h:ℂ)-w j‖)
    (hb : (∑ j, ‖w j‖) ≤ (m:ℝ)+h) :
    (∫ x in δ..T, ‖endpointF9 h w x‖) ≤ (T-δ)*Real.exp (Hhi-
      (η^3/(2*(Hhi+3)^2))*(Hlo^2*((m:ℝ)/2)/(2*(1+2*Hhi))^2)) := by
  let E := Real.exp (Hhi-(η^3/(2*(Hhi+3)^2))*(Hlo^2*((m:ℝ)/2)/(2*(1+2*Hhi))^2))
  have hh : 0 < h := hlo.trans_le hhlo
  have he : (∫ x in δ..T, ‖endpointF9 h w x‖) ≤ ∫ _x in δ..T, E := by
    apply intervalIntegral.integral_mono_on hδT
    · exact (endpointF_continuous9 h w).norm.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    · intro x hx
      exact reciprocal_middle_decay12 hm h Hlo Hhi x η w hlo hhlo hhhi hη
        (hδ.trans (div_le_div_of_nonneg_right hx.1 hh.le))
        ((div_le_div_of_nonneg_right hx.2 hh.le).trans hT) hex hb
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  exact he

-- If the average real part tends to zero, this inequality forces the
-- imaginary second moment to vanish; the preceding bound keeps S positive.
theorem imaginary_square_deficit12 (z : ℂ) (L : ℝ) (hL : ‖1-z‖ ≤ L) :
    z.im^2 ≤ 2*L*(‖1-z‖-(1-z).re) := by
  have hr := Complex.abs_re_le_norm (1-z)
  have ha : (1-z).re ≤ ‖1-z‖ := (le_abs_self _).trans hr
  have hb : ‖1-z‖+(1-z).re ≤ 2*L := by linarith
  have hc := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ha)
  have he : ‖1-z‖^2 = (1-z).re^2+z.im^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_im, Complex.one_im]
    ring
  nlinarith only [hc,he]

-- Radial loss for roots after moving the endpoint by b.
def rootSqrtLoss12 {m : ℕ} (r : Fin m → ℝ) (b : ℝ) : ℝ :=
  ∑ i, (Real.sqrt (r i+b)-1)^2

def reciprocalRadialLoss12 {m : ℕ} (q : Fin m → ℂ) : ℝ := ∑ j, (1-‖q j‖)

theorem shifted_root_product12 {m : ℕ} (r : Fin m → ℝ) (b : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hb : 0 ≤ b) (hs : (∑ i, r i) = (m:ℝ)+1) :
    (∏ i, (r i+b)) ≤ Real.exp (1+(m:ℝ)*b-rootSqrtLoss12 r b) := by
  refine (prod_exp_bound12 (fun i => r i+b) (fun i => r i+b-1-(Real.sqrt (r i+b)-1)^2)
    (fun i => add_nonneg (hr i) hb) (fun i => sqrt_deficit_exp12 _ (add_nonneg (hr i) hb))).trans ?_
  apply Real.exp_le_exp.mpr
  unfold rootSqrtLoss12
  have hc (a : ℝ) : (∑ _i : Fin m, a) = (m:ℝ)*a := by
    simp [nsmul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, hs, mul_one]
  ring_nf <;> exact le_rfl

theorem reciprocal_product_deficit12 {m : ℕ} (q : Fin m → ℂ) :
    (∏ j, ‖q j‖) ≤ Real.exp (-reciprocalRadialLoss12 q) := by
  refine (prod_exp_bound12 (fun j => ‖q j‖) (fun j => ‖q j‖-1)
    (fun _ => norm_nonneg _) ?_).trans ?_
  · intro j
    have h := Real.add_one_le_exp (‖q j‖-1)
    linarith
  · apply Real.exp_le_exp.mpr
    unfold reciprocalRadialLoss12
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith

-- This finite inequality replaces the logarithmic weak-limit/Jensen step.
-- In an application d is a positive lower bound from Step11.
theorem moving_product_losses12 {m : ℕ} (r : Fin m → ℝ) (q : Fin m → ℂ)
    (b d : ℝ) (hr : ∀ i, 0 ≤ r i) (hb : 0 ≤ b) (hd : 0 < d)
    (hs : (∑ i, r i) = (m:ℝ)+1)
    (hJ : d ≤ (∏ j, ‖q j‖)*(∏ i, (r i+b))) :
    reciprocalRadialLoss12 q+rootSqrtLoss12 r b ≤ 1+(m:ℝ)*b-Real.log d := by
  have h₁ := reciprocal_product_deficit12 q
  have h₂ := shifted_root_product12 r b hr hb hs
  have hp := mul_le_mul h₁ h₂
    (Finset.prod_nonneg (fun i _ => add_nonneg (hr i) hb)) (Real.exp_nonneg _)
  rw [← Real.exp_add] at hp
  have hlog : Real.log d ≤ -reciprocalRadialLoss12 q+(1+(m:ℝ)*b-rootSqrtLoss12 r b) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hd]
    exact hJ.trans hp
  linarith

-- Transfer the moving endpoint identity to the finite radial-loss estimate.
theorem normalized_moving_losses12 {m : ℕ} (hm : 0 < m) (a b d : ℝ)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hd : 0 < d)
    (y w : Fin m → ℂ) (hbudget : otherBudget y 0 = (m:ℝ)+1)
    (hf : CriticalFactorization (a:ℂ) y w)
    (hne : ∀ j, (realCentre8 m a:ℂ)-w j ≠ 0)
    (hJ : d ≤ endpointK9 m (realCentre8 m a)*‖endpointJ9 (realCentre8 m a) w b‖) :
    reciprocalRadialLoss12 (reciprocal8 (realCentre8 m a) w)+
      rootSqrtLoss12 (fun i => ‖y i‖) b ≤ 1+(m:ℝ)*b-Real.log d := by
  apply moving_product_losses12 _ _ b d (fun _ => norm_nonneg _) hb0 hd
  · simpa [otherBudget] using hbudget
  · have hk : 0 < endpointK9 m (realCentre8 m a) := by
      unfold endpointK9 realCentre8
      have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
      positivity
    have hn := endpointJ_norm9 hm a b ha y w hf hne
    have hnorm : ‖(b:ℂ)-(a:ℂ)‖ ≤ a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hfact : endpointK9 m (realCentre8 m a)* (a/((m:ℝ)+1)) = 1 := by
      have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
      unfold endpointK9 realCentre8
      have hn : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp [hmR.ne',ha.ne',hn] <;> ring
    have hfac : endpointK9 m (realCentre8 m a)*(‖(b:ℂ)-(a:ℂ)‖/((m:ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ endpointK9 m (realCentre8 m a)*(a/((m:ℝ)+1)) := by gcongr
        _ = 1 := hfact
    have hp : (∏ i, ‖(b:ℂ)-y i‖) ≤ ∏ i, (‖y i‖+b) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro i _
      calc
        ‖(b:ℂ)-y i‖ ≤ ‖(b:ℂ)‖+‖y i‖ := norm_sub_le _ _
        _ = _ := by rw [Complex.norm_of_nonneg hb0]; ring
    rw [hn] at hJ
    unfold endpointPi9 at hJ
    calc
      d ≤ endpointK9 m (realCentre8 m a)*
        ((‖(b:ℂ)-(a:ℂ)‖/((m:ℝ)+1))*(∏ j, ‖reciprocal8 (realCentre8 m a) w j‖)*
          ∏ i, ‖(b:ℂ)-y i‖) := hJ
      _ = (endpointK9 m (realCentre8 m a)*(‖(b:ℂ)-(a:ℂ)‖/((m:ℝ)+1)))*
          ((∏ j, ‖reciprocal8 (realCentre8 m a) w j‖)*(∏ i, ‖(b:ℂ)-y i‖)) := by ring
      _ ≤ 1*((∏ j, ‖reciprocal8 (realCentre8 m a) w j‖)*(∏ i, ‖(b:ℂ)-y i‖)) := by
        exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

-- Quantitative passage from shifted square-root loss to the unshifted
-- mean absolute radial deviation. The bound is uniform even for large roots.
theorem radial_abs_loss12 (r b ε : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) (he : 0 ≤ ε) :
    ε*|r-1| ≤ (Real.sqrt (r+b)-1)^2+ε^2*(r+b+1)+ε*b := by
  let u := Real.sqrt (r+b)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu : u^2 = r+b := Real.sq_sqrt (add_nonneg hr hb)
  have hfactor : |r+b-1| = |u-1| * (u+1) := by
    rw [show r+b-1 = (u-1)*(u+1) by nlinarith only [hu], abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ u+1)]
  have htri : |r-1| ≤ |r+b-1|+b := by
    calc
      |r-1| = |(r+b-1)+(-b)| := by congr 1; ring
      _ ≤ |r+b-1|+|-b| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_of_nonneg hb]
  have hmul := mul_le_mul_of_nonneg_left htri he
  rw [hfactor] at hmul
  have hyoung := sq_nonneg (|u-1| - ε*(u+1))
  have huplus : (u+1)^2 ≤ 2*(r+b+1) := by nlinarith only [hu,sq_nonneg (u-1)]
  have hupper := mul_le_mul_of_nonneg_left huplus (sq_nonneg ε)
  change ε*|r-1| ≤ (u-1)^2+ε^2*(r+b+1)+ε*b
  have hsq : |u-1| ^ 2 = (u-1)^2 := sq_abs _
  nlinarith only [hmul,hyoung,hupper,hsq,sq_nonneg (u-1)]

theorem radial_sum_loss12 {m : ℕ} (r : Fin m → ℝ) (b ε : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (hs : (∑ i, r i) = (m:ℝ)+1) :
    ε*(∑ i, |r i-1|) ≤ rootSqrtLoss12 r b +
      ε^2*((m:ℝ)+1+(m:ℝ)*b+(m:ℝ))+(m:ℝ)*(ε*b) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => radial_abs_loss12 (r i) b ε (hr i) hb he)
  have hc (a : ℝ) : (∑ _i : Fin m, a) = (m:ℝ)*a := by
    simp [nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc, hs, mul_one] at h
  unfold rootSqrtLoss12
  nlinarith only [h]

-- Combine the two finite estimates; dividing by m and taking b down to
-- zero (with epsilon fixed) gives the manuscript's radial L1 conclusion.
theorem moving_radial_bound12 {m : ℕ} (r : Fin m → ℝ) (q : Fin m → ℂ)
    (b d ε : ℝ) (hr : ∀ i, 0 ≤ r i) (hq : ∀ j, ‖q j‖ ≤ 1)
    (hb : 0 ≤ b) (hd : 0 < d) (he : 0 ≤ ε)
    (hs : (∑ i, r i) = (m:ℝ)+1)
    (hJ : d ≤ (∏ j, ‖q j‖)*(∏ i, (r i+b))) :
    reciprocalRadialLoss12 q ≤ 1+(m:ℝ)*b-Real.log d ∧
    ε*(∑ i, |r i-1|) ≤ 1+(m:ℝ)*b-Real.log d+
      ε^2*((m:ℝ)+1+(m:ℝ)*b+(m:ℝ))+(m:ℝ)*(ε*b) := by
  have hQ : 0 ≤ reciprocalRadialLoss12 q := by
    unfold reciprocalRadialLoss12
    exact Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (hq j))
  have hR : 0 ≤ rootSqrtLoss12 r b := by
    unfold rootSqrtLoss12
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hboth := moving_product_losses12 r q b d hr hb hd hs hJ
  have hL1 := radial_sum_loss12 r b ε hr hb he hs
  constructor
  · linarith only [hboth,hR]
  · linarith only [hboth,hQ,hL1]

-- The strong scalar minimum used to force the limiting h to equal one.
theorem exp_ratio_minimum12 (x : ℝ) (hx : 0 < x) :
    Real.exp 1 ≤ Real.exp x/x := by
  apply (le_div_iff₀ hx).2
  have h := Real.add_one_le_exp (x-1)
  have h' : x ≤ Real.exp (x-1) := by linarith
  calc
    Real.exp 1*x ≤ Real.exp 1*Real.exp (x-1) := mul_le_mul_of_nonneg_left h' (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exp_ratio_rigid12 (x : ℝ) (hx : 0 < x) (he : Real.exp x/x ≤ Real.exp 1) : x=1 := by
  have h := (div_le_iff₀ hx).1 he
  have h' : Real.exp (x-1) ≤ x := by
    rw [Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    simpa [mul_comm] using h
  have hlog : x-1 ≤ Real.log x := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hx]
    exact h'
  by_contra hn
  have hs := Real.log_lt_sub_one_of_pos hx hn
  linarith

-- Stronger finite version of the manuscript's phase-sign inequality.
-- No normalization q/|q| and no asymptotic error is needed.
theorem reciprocal_phase_identity12 (q : ℂ) :
    -((q-1)^2).re = q.re*‖q-1‖^2-(1-q.re)*(1-‖q‖^2) := by
  rw [pow_two, Complex.mul_re]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  ring

theorem reciprocal_phase_bound12 (q : ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hr : c ≤ q.re) (hq : ‖q‖ ≤ 1) (hne : q ≠ 0) :
    c*‖q-1‖^2+2*Real.log ‖q‖ ≤ -((q-1)^2).re := by
  rw [reciprocal_phase_identity12]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hne
  have hqre := (le_abs_self q.re).trans (Complex.abs_re_le_norm q)
  have hqre1 : q.re ≤ 1 := hqre.trans hq
  have hrad : 0 ≤ 1-‖q‖^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 1+‖q‖ by positivity)]
  have hprod := mul_le_mul_of_nonneg_right (show 1-q.re ≤ 1 by linarith) hrad
  have hrad2 : 1-‖q‖^2 ≤ 2*(1-‖q‖) := by nlinarith only [sq_nonneg (1-‖q‖)]
  have hl := Real.log_le_sub_one_of_pos hq0
  have hc' := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖q-1‖)
  linarith only [hprod,hrad2,hl,hc']

-- Exact logarithmic losses at the unshifted endpoint.
def rootLogLoss12 {m : ℕ} (r : Fin m → ℝ) (r0 : ℝ) : ℝ :=
  ∑ i, (r i/r0-1-Real.log (r i/r0))

def reciprocalLogLoss12 {m : ℕ} (q : Fin m → ℂ) : ℝ :=
  ∑ j, -Real.log ‖q j‖

theorem rootLogLoss_nonneg12 {m : ℕ} (r : Fin m → ℝ) (r0 : ℝ)
    (hr : ∀ i, 0 < r i) (h0 : 0 < r0) : 0 ≤ rootLogLoss12 r r0 := by
  unfold rootLogLoss12
  apply Finset.sum_nonneg
  intro i _
  have hh := Real.log_le_sub_one_of_pos (div_pos (hr i) h0)
  linarith

theorem reciprocalLogLoss_pos12 {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ < 1) (hne : ∀ j, q j ≠ 0) : 0 < reciprocalLogLoss12 q := by
  have hpoint (j : Fin m) : 0 < -Real.log ‖q j‖ := by
    have hh := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hne j))
    linarith [hq j]
  unfold reciprocalLogLoss12
  apply Finset.sum_pos
  · intro i _
    exact hpoint i
  · exact ⟨⟨0,hm⟩, Finset.mem_univ _⟩

-- A direct quadratic deficit bound, obtained from the square-root trick.
theorem rootLogLoss_scalar12 (t : ℝ) (ht : 0 < t) :
    (Real.sqrt t-1)^2 ≤ t-1-Real.log t := by
  have h := sqrt_deficit_exp12 t ht.le
  have hh : Real.log t ≤ t-1-(Real.sqrt t-1)^2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log ht]
    exact h
  linarith

theorem log_loss_exact12 {m : ℕ} (r : Fin m → ℝ) (q : Fin m → ℂ) (r0 : ℝ)
    (h0 : 0 < r0) (hr : ∀ i, 0 < r i) (hq : ∀ j, q j ≠ 0)
    (hs : (∑ i, r i) = (m:ℝ)*r0) :
    Real.log (((∏ j, ‖q j‖)*(∏ i, r i))/r0^m) =
      -rootLogLoss12 r r0-reciprocalLogLoss12 q := by
  have hpq : 0 < ∏ j, ‖q j‖ := Finset.prod_pos (fun j _ => norm_pos_iff.mpr (hq j))
  have hpr : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  rw [Real.log_div (mul_ne_zero hpq.ne' hpr.ne') (pow_ne_zero _ h0.ne'),
    Real.log_mul hpq.ne' hpr.ne',
    Real.log_prod Finset.univ (fun j : Fin m => ‖q j‖) (fun j _ => (norm_pos_iff.mpr (hq j)).ne'),
    Real.log_prod Finset.univ r (fun i _ => (hr i).ne'), Real.log_pow]
  unfold rootLogLoss12 reciprocalLogLoss12
  have he (i : Fin m) : Real.log (r i/r0) = Real.log (r i)-Real.log r0 :=
    Real.log_div (hr i).ne' h0.ne'
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hs]
  have hr0 : (m:ℝ)*r0/r0 = (m:ℝ) := by field_simp [h0.ne']
  rw [hr0]
  ring

-- Final *algebraic* absorption. The two estimates in the hypotheses still
-- have to be supplied by the analytic second-order and centroid arguments.
-- Parameter T denotes (Re lambda - 1)^2 and W denotes V/m.
theorem stability_absorption12 (D P T W I c C ε p : ℝ)
    (hD : 0 ≤ D) (hP : 0 < P) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hc : 0 < c) (hC : 0 ≤ C) (he : 0 ≤ ε) (hp : 0 ≤ p)
    (ha : D+P+c*T+c*W ≤ C*I+p*P)
    (hi : I ≤ ε*(D+P+T+W))
    (hsmall : C*ε ≤ c/2) (hsmall' : C*ε+p ≤ 1/2) : False := by
  have hmul := mul_le_mul_of_nonneg_left hi hC
  have hD' := mul_le_mul_of_nonneg_right (show C*ε ≤ 1/2 by linarith) hD
  have hP' := mul_le_mul_of_nonneg_right hsmall' hP.le
  have hT' := mul_le_mul_of_nonneg_right hsmall hT
  have hW' := mul_le_mul_of_nonneg_right hsmall hW
  nlinarith only [ha,hmul,hD',hP',hT',hW',hP,hD,mul_nonneg hc.le hT,mul_nonneg hc.le hW]

/-! Centered second-order expansion, local part of the stability argument.
The estimates here retain the square deviation even when it is arbitrarily
small. See later sections for candidate integrated remainder and finite centroid estimates. -/

-- Complex version of the centered logarithmic expansion.  The scalar z
-- is allowed to be complex because z = t / (1 - t * lambda).
def centeredResidual12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∑ j, logResidual10 (z * d j)

def centeredQuadratic12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ) : ℂ :=
  -(z^2 / 2) * arrayB10 d

theorem centered_product_exp12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ)
    (hs : ∑ j, d j = 0) (hsmall : ∀ j, ‖z * d j‖ ≤ 1/2) :
    (∏ j, (1-z*d j)) =
      Complex.exp (centeredQuadratic12 d z + centeredResidual12 d z) := by
  have hlog : (∑ j, Complex.log (1-z*d j)) =
      centeredQuadratic12 d z + centeredResidual12 d z := by
    have he : (∑ j, Complex.log (1-z*d j)) =
        -z*(∑ j, d j) + centeredQuadratic12 d z + centeredResidual12 d z := by
      unfold centeredQuadratic12 centeredResidual12 arrayB10
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold logResidual10
      ring
    simpa [hs] using he
  rw [← hlog, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  exact (Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_slit10 (hsmall j)))).symm

theorem centered_residual_bound12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hd : ∀ j, ‖d j‖ ≤ L)
    (hsmall : ∀ j, ‖z*d j‖ ≤ 1/2) :
    ‖centeredResidual12 d z‖ ≤ 2*‖z‖^3*L*arrayS10 d := by
  unfold centeredResidual12 arrayS10
  calc
    ‖∑ j, logResidual10 (z*d j)‖ ≤ ∑ j, ‖logResidual10 (z*d j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (2*‖z‖^3*L)*‖d j‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := logResidual_bound10 (hsmall j)
      rw [norm_mul, mul_pow] at h
      apply h.trans
      have hp : ‖d j‖^3 ≤ L*‖d j‖^2 := by
        calc
          ‖d j‖^3 = ‖d j‖*‖d j‖^2 := by ring
          _ ≤ L*‖d j‖^2 := mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)
      calc
        2*(‖z‖^3*‖d j‖^3) = (2*‖z‖^3)*‖d j‖^3 := by ring
        _ ≤ (2*‖z‖^3)*(L*‖d j‖^2) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

theorem centered_quadratic_bound12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ) :
    ‖centeredQuadratic12 d z‖ ≤ ‖z‖^2/2*arrayS10 d := by
  unfold centeredQuadratic12
  rw [norm_mul, norm_neg, norm_div, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (arrayB_norm10 d) (by positivity)

-- The exponent need not be small: this is the global Taylor envelope.
theorem exp_centered_error12 (Q R : ℂ) (U W : ℝ)
    (hQ : ‖Q‖ ≤ U) (hR : ‖R‖ ≤ W) :
    ‖Complex.exp (Q+R)-(1+Q)‖ ≤ W+(U+W)^2*Real.exp (U+W) := by
  have hU : 0 ≤ U := (norm_nonneg Q).trans hQ
  have hW : 0 ≤ W := (norm_nonneg R).trans hR
  have hsum : ‖Q+R‖ ≤ U+W := (norm_add_le Q R).trans (add_le_add hQ hR)
  have ht : ‖Complex.exp (Q+R)-(1+(Q+R))‖ ≤ ‖Q+R‖^2*Real.exp ‖Q+R‖ := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_assoc, add_comm, add_left_comm] using
      Complex.norm_exp_sub_sum_le_norm_mul_exp (Q+R) 2
  calc
    ‖Complex.exp (Q+R)-(1+Q)‖ = ‖(Complex.exp (Q+R)-(1+(Q+R)))+R‖ := by congr 1; ring
    _ ≤ ‖Complex.exp (Q+R)-(1+(Q+R))‖+‖R‖ := norm_add_le _ _
    _ ≤ ‖Q+R‖^2*Real.exp ‖Q+R‖+W := add_le_add ht hR
    _ ≤ W+(U+W)^2*Real.exp (U+W) := by
      rw [add_comm W]
      apply add_le_add_right
      apply mul_le_mul
      · nlinarith only [hsum, norm_nonneg (Q+R), hU, hW,
          mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ U+W+‖Q+R‖ by linarith [norm_nonneg (Q+R)])]
      · exact Real.exp_le_exp.mpr hsum
      · positivity
      · positivity

-- Exact finite-product second-order error. S = sum of centered squares;
-- the right-hand side vanishes when S = 0, with no additive error floor.
theorem centered_product_error12 {m : ℕ} (d : Fin m → ℂ) (z : ℂ) (L : ℝ)
    (hs : ∑ j, d j = 0) (hL : 0 ≤ L) (hd : ∀ j, ‖d j‖ ≤ L)
    (hsmall : ∀ j, ‖z*d j‖ ≤ 1/2) :
    ‖(∏ j, (1-z*d j))-(1+centeredQuadratic12 d z)‖ ≤
      2*‖z‖^3*L*arrayS10 d +
      (‖z‖^2/2*arrayS10 d+2*‖z‖^3*L*arrayS10 d)^2 *
        Real.exp (‖z‖^2/2*arrayS10 d+2*‖z‖^3*L*arrayS10 d) := by
  rw [centered_product_exp12 d z hs hsmall]
  exact exp_centered_error12 _ _ _ _ (centered_quadratic_bound12 d z)
    (centered_residual_bound12 d z L hL hd hsmall)

-- Transfer the centered estimate to the actual product F(t).
theorem centered_factorization12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ) (t : ℝ)
    (hn : 1-(t:ℂ)*lam ≠ 0) :
    arrayF10 x t = (1-(t:ℂ)*lam)^m *
      ∏ j, (1-((t:ℂ)/(1-(t:ℂ)*lam))*(x j-lam)) := by
  unfold arrayF10
  calc
    (∏ j, (1-(t:ℂ)*x j)) =
        ∏ j, ((1-(t:ℂ)*lam)*(1-((t:ℂ)/(1-(t:ℂ)*lam))*(x j-lam))) := by
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hn] <;> ring
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

-- The following is the precise local second-order estimate needed by the
-- manuscript. The unproved work after this lemma is integration and the
-- control of the complementary interval; no such result is assumed here.
theorem centered_local_error12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ) (t L : ℝ)
    (hs : ∑ j, (x j-lam) = 0) (hL : 0 ≤ L)
    (hd : ∀ j, ‖x j-lam‖ ≤ L) (hn : 1-(t:ℂ)*lam ≠ 0)
    (hsmall : ∀ j, ‖((t:ℂ)/(1-(t:ℂ)*lam))*(x j-lam)‖ ≤ 1/2) :
    let d : Fin m → ℂ := fun j => x j-lam
    let z : ℂ := (t:ℂ)/(1-(t:ℂ)*lam)
    let W : ℝ := 2*‖z‖^3*L*arrayS10 d
    let U : ℝ := ‖z‖^2/2*arrayS10 d
    ‖arrayF10 x t-(1-(t:ℂ)*lam)^m*(1+centeredQuadratic12 d z)‖ ≤
       ‖1-(t:ℂ)*lam‖^m*(W+(U+W)^2*Real.exp (U+W)) := by
  dsimp only
  rw [centered_factorization12 x lam t hn, ← mul_sub, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (centered_product_error12 (fun j => x j-lam) ((t:ℂ)/(1-(t:ℂ)*lam)) L hs hL hd hsmall)
    (by positivity)


/-! Exact finite identities in the bounded-scale rigidity and stability
argument. These are proved without importing any additional axiom. -/

-- The loss controls the squared radial error, not just its mean.
theorem root_radial_quadratic12 (r : ℝ) (hr : 0 < r) (h4 : r ≤ 4) :
    (r-1)^2 ≤ 9*(r-1-Real.log r) := by
  have h := rootLogLoss_scalar12 r hr
  have hs := Real.sq_sqrt hr.le
  have hs0 := Real.sqrt_nonneg r
  have hs2 : Real.sqrt r ≤ 2 := by
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (show 0 < Real.sqrt r+2 by positivity)
    nlinarith only [hh, hs, h4]
  have hfac : r-1 = (Real.sqrt r-1)*(Real.sqrt r+1) := by nlinarith only [hs]
  have hb : (Real.sqrt r+1)^2 ≤ 9 := by
    have hp := mul_nonneg (show 0 ≤ 2-Real.sqrt r by linarith) (show 0 ≤ Real.sqrt r+4 by positivity)
    nlinarith only [hp]
  calc
    (r-1)^2 = (Real.sqrt r-1)^2*(Real.sqrt r+1)^2 := by rw [hfac, mul_pow]
    _ ≤ (Real.sqrt r-1)^2*9 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ _ := by linarith only [h]

theorem root_radial_square_sum12 {m : ℕ} (r : Fin m → ℝ) (r0 : ℝ)
    (h0 : 0 < r0) (hr : ∀ j, 0 < r j) (h4 : ∀ j, r j/r0 ≤ 4) :
    (∑ j, (r j-r0)^2) ≤ 9*r0^2*rootLogLoss12 r r0 := by
  have hp (j : Fin m) : (r j-r0)^2 ≤ 9*r0^2*(r j/r0-1-Real.log (r j/r0)) := by
    have h := root_radial_quadratic12 (r j/r0) (div_pos (hr j) h0) (h4 j)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg r0)
    have he : r0*(r j/r0-1)=r j-r0 := by field_simp [h0.ne'] <;> ring
    calc
      (r j-r0)^2 = r0^2*(r j/r0-1)^2 := by rw [← he, mul_pow]
      _ ≤ _ := by nlinarith only [h']
  unfold rootLogLoss12
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => hp j)

-- Schur weights also give the pointwise Gauss-Lucas modulus bound.
theorem critical_max_norm12 {m : ℕ} {z : Fin (m+1) → ℂ} {w : Fin m → ℂ}
    (S : SchurWeights8 z w) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (j : Fin m) :
    ‖w j‖ ≤ R := by
  calc
    ‖w j‖ ≤ ∑ i, S.p j i * ‖z i‖ := schurWeights_row_norm8 S j
    _ ≤ ∑ i, S.p j i * R := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hz i) (S.nonneg j i))
    _ = R := by rw [← Finset.sum_mul, S.row_sum j, one_mul]

-- For q = (h-w)^(-1), the phase constraint follows directly from
-- |h q-1| = |q| |w|, as in the original proof.
theorem reciprocal_phase_from_radius12 (h R : ℝ) (q w : ℂ)
    (hh : 0 < h) (hq : 0 < ‖q‖) (hR : 0 ≤ R) (hw : ‖w‖ ≤ R)
    (he : (h:ℂ)*q = 1+w*q) :
    1+(h^2-R^2)*‖q‖^2 ≤ 2*h*q.re := by
  have hEq : (h:ℂ)*q-1 = w*q := by rw [he]; ring
  have hnorm : ‖(h:ℂ)*q-1‖ = ‖w‖*‖q‖ := by rw [hEq, norm_mul]
  have hn : ‖(h:ℂ)*q-1‖ ≤ R*‖q‖ := hnorm.le.trans
    (mul_le_mul_of_nonneg_right hw hq.le)
  have hs := mul_le_mul hn hn (norm_nonneg _) (mul_nonneg hR hq.le)
  have hsq : ‖(h:ℂ)*q-1‖^2 = h^2*‖q‖^2-2*h*q.re+1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
    ring
  nlinarith only [hs,hsq]

-- A uniform numerical neighborhood of h=R=1 is sufficient to force
-- Re q >= 1/4. No passage to a limiting phase measure is needed here.
theorem reciprocal_phase_quarter12 (h R : ℝ) (q w : ℂ)
    (hh : 9/10 ≤ h) (hh' : h ≤ 11/10) (hR : 0 ≤ R) (hR' : R ≤ 11/10)
    (hq : 0 < ‖q‖) (hq' : ‖q‖ ≤ 1) (hw : ‖w‖ ≤ R)
    (he : (h:ℂ)*q = 1+w*q) : 1/4 ≤ q.re := by
  have hp := reciprocal_phase_from_radius12 h R q w (by linarith) hq hR hw he
  have hh2 : (9/10:ℝ)^2 ≤ h^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+9/10 by linarith)]
  have hR2 : R^2 ≤ (11/10:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR') (show 0 ≤ 11/10+R by linarith)]
  have hq2 : ‖q‖^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ 1+‖q‖ by positivity)]
  have hb := mul_le_mul_of_nonneg_right (show -(2/5:ℝ) ≤ h^2-R^2 by linarith) (sq_nonneg ‖q‖)
  have hb' := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ (2/5:ℝ) by norm_num)
  by_contra! hn
  have hc := mul_lt_mul_of_pos_left hn (show 0 < 2*h by linarith)
  nlinarith only [hp,hb,hb',hc,hh']

-- Shift a centered second moment by an arbitrary constant.
theorem centered_square_shift12 {m : ℕ} (d : Fin m → ℂ) (a : ℂ)
    (hs : ∑ j, d j = 0) :
    (∑ j, (d j+a)^2) = (∑ j, d j^2)+(m:ℂ)*a^2 := by
  have hp (j : Fin m) : (d j+a)^2 = d j^2+(2*a)*d j+a^2 := by ring
  simp_rw [hp]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, nsmul_eq_mul]

theorem centered_norm_shift12 {m : ℕ} (d : Fin m → ℂ) (a : ℂ)
    (hs : ∑ j, d j = 0) :
    (∑ j, ‖d j+a‖^2) = (∑ j, ‖d j‖^2)+(m:ℝ)*‖a‖^2 := by
  have hr : (∑ j, (d j).re) = 0 := by simpa using congrArg Complex.re hs
  have hi : (∑ j, (d j).im) = 0 := by simpa using congrArg Complex.im hs
  have hp (j : Fin m) : ‖d j+a‖^2 = ‖d j‖^2+2*a.re*(d j).re+2*a.im*(d j).im+‖a‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp_rw [hp]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hi, nsmul_eq_mul]

theorem mean_centered_sum12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ)
    (hs : ∑ j, x j = (m:ℂ)*lam) : ∑ j, (x j-lam) = 0 := by
  simp [Finset.sum_sub_distrib, hs, nsmul_eq_mul]

-- Unnormalized form of the manuscript's inequality (large-sign).
-- Taking q_j scaled by h and dividing by m gives the estimate for M2.
theorem centered_phase_sign12 {m : ℕ} (q : Fin m → ℂ) (lam : ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hq : ∀ j, ‖q j‖ ≤ 1) (hne : ∀ j, q j ≠ 0)
    (hr : ∀ j, c ≤ (q j).re) (hs : ∑ j, q j = (m:ℂ)*lam) :
    c*(∑ j, ‖q j-lam‖^2)-(m:ℝ)*lam.im^2-2*reciprocalLogLoss12 q ≤
      -((∑ j, (q j-lam)^2).re) := by
  let d : Fin m → ℂ := fun j => q j-lam
  have hz : ∑ j, d j = 0 := mean_centered_sum12 q lam hs
  have hsq := centered_square_shift12 d (lam-1) hz
  have hnorm := centered_norm_shift12 d (lam-1) hz
  have hf (j : Fin m) : d j+(lam-1)=q j-1 := by dsimp [d]; ring
  simp_rw [hf] at hsq hnorm
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun j _ => reciprocal_phase_bound12 (q j) c hc (hr j) (hq j) (hne j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Complex.re_sum] at hp
  have hre := congrArg Complex.re hsq
  have hmc : ((m:ℂ)*(lam-1)^2).re = (m:ℝ)*((lam.re-1)^2-lam.im^2) := by
    rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    congr 1
    simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    -- congr and simp close the real-part identity.
  rw [Complex.add_re, hmc] at hre
  have hP : reciprocalLogLoss12 q = -(∑ j, Real.log ‖q j‖) := by
    unfold reciprocalLogLoss12
    rw [Finset.sum_neg_distrib]
  have hnon : 0 ≤ c*((m:ℝ)*‖lam-1‖^2) := by positivity
  have hnon' : 0 ≤ (m:ℝ)*(lam.re-1)^2 := by positivity
  change c*(∑ j, ‖d j‖^2)-(m:ℝ)*lam.im^2-2*reciprocalLogLoss12 q ≤ -((∑ j, (d j)^2).re)
  rw [hnorm] at hp
  have hsumre : (∑ j, -((q j-1)^2).re) = -((∑ j, (q j-1)^2).re) := by
    rw [Finset.sum_neg_distrib, Complex.re_sum]
  rw [hsumre, hre] at hp
  rw [hP]
  ring_nf at hp hnon hnon' ⊢
  linarith only [hp, hnon, hnon']

-- Pointwise inverse/conjugate error used in the centroid estimate.
-- Expressed by the inverse's norm so it can be summed with P0.
theorem inverse_conjugate_error12 (q : ℂ) (hq : q ≠ 0) :
    ‖q⁻¹-star q‖ = |‖q‖⁻¹-‖q‖| := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have he : q⁻¹-star q = star q * (((‖q‖^2)⁻¹-1 : ℝ):ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq]
    change star q * (((‖q‖^2)⁻¹ : ℝ):ℂ)-star q = _
    push_cast
    ring
  rw [he, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖q‖ * |(‖q‖^2)⁻¹-1| = |‖q‖*((‖q‖^2)⁻¹-1)| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg q)]
    _ = _ := by
      congr 1
      field_simp [hn] <;> ring

theorem inverse_radial_error12 (q : ℂ) (hq : 1/2 ≤ ‖q‖) (hq' : ‖q‖ ≤ 1) :
    ‖q⁻¹-star q‖ ≤ -3*Real.log ‖q‖ := by
  have hpos : 0 < ‖q‖ := by linarith
  rw [inverse_conjugate_error12 q (norm_pos_iff.mp hpos)]
  have hnon : 0 ≤ ‖q‖⁻¹-‖q‖ := by
    have he : 1 ≤ ‖q‖⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hpos).2 (by simpa using hq')
    linarith
  rw [abs_of_nonneg hnon]
  have hi : ‖q‖⁻¹ ≤ 2 := by rw [← one_div]; exact (div_le_iff₀ hpos).2 (by linarith)
  have he : ‖q‖⁻¹-‖q‖ = (1-‖q‖)*(1+‖q‖⁻¹) := by field_simp [hpos.ne'] <;> ring
  rw [he]
  have hb := mul_le_mul_of_nonneg_left (show 1+‖q‖⁻¹ ≤ 3 by linarith) (sub_nonneg.mpr hq')
  have hl := Real.log_le_sub_one_of_pos hpos
  linarith only [hb,hl]

-- Transfer the inverse-conjugate error to the critical-point centroid.
theorem reciprocal_imaginary_error12 {m : ℕ} (h : ℝ) (q w : Fin m → ℂ)
    (hq : ∀ j, 1/2 ≤ ‖q j‖) (hq' : ∀ j, ‖q j‖ ≤ 1)
    (he : ∀ j, (q j)⁻¹ = (h:ℂ)-w j) :
    |(∑ j, q j).im-(∑ j, w j).im| ≤ 3*reciprocalLogLoss12 q := by
  have hp (j : Fin m) : |(q j).im-(w j).im| ≤ -3*Real.log ‖q j‖ := by
    have hbound := inverse_radial_error12 (q j) (hq j) (hq' j)
    have him := Complex.abs_im_le_norm ((q j)⁻¹-star (q j))
    rw [he j] at him hbound
    have hh : (((h:ℂ)-w j)-star (q j)).im = (q j).im-(w j).im := by
      simp [Complex.sub_im] <;> ring
    rw [hh] at him
    exact him.trans hbound
  rw [Complex.im_sum, Complex.im_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ j, ((q j).im-(w j).im)| ≤ ∑ j, |(q j).im-(w j).im| := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun j => (q j).im-(w j).im))
    _ ≤ ∑ j, -3*Real.log ‖q j‖ := Finset.sum_le_sum (fun j _ => hp j)
    _ = 3*reciprocalLogLoss12 q := by unfold reciprocalLogLoss12; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

-- In the last absorption step the exponentially small power of B0
-- can be removed by elementary finite inequalities.
theorem small_power_absorb12 (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hhalf : B ≤ 1/2) :
    B^(m+1) ≤ (1/2:ℝ)^m*B := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hhalf m) hB

theorem centroid_power_absorb12 (D P T V I B C e : ℝ)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hT : 0 ≤ T) (hV : 0 ≤ V) (hI : 0 ≤ I)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hsmall : C*e ≤ 1/2)
    (hi : I ≤ D+P+e*B) (hb : B ≤ C*(T+V+I)) :
    I ≤ 2*(D+P)+2*C*e*(T+V) := by
  have hh := mul_le_mul_of_nonneg_left hb he
  have hhalf := mul_le_mul_of_nonneg_right hsmall hI
  nlinarith only [hi,hh,hhalf]


-- The exact centred primitive and integral in the original manuscript.
def centeredIntegral12 (m : ℕ) (lam : ℂ) : ℂ :=
  (m:ℂ)*∫ t in (-1/(m:ℝ))..1, (1-(t:ℂ)*lam)^m

theorem centered_primitive_deriv12 (m : ℕ) (lam : ℂ) (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => -(1-(u:ℂ)*lam)^(m+1)/(((m:ℂ)+1)*lam))
      ((1-(t:ℂ)*lam)^m) t := by
  have hn : (m:ℂ)+1 ≠ 0 := degree_complex_ne_zero m
  have hd : HasDerivAt (fun z : ℂ => 1-z*lam) (-lam) (t:ℂ) := by
    simpa using ((hasDerivAt_id' (t:ℂ)).mul_const lam).const_sub (1:ℂ)
  have hp := ((hd.pow (m+1)).neg.div_const (((m:ℂ)+1)*lam)).comp_ofReal
  convert hp using 1 <;> (try simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]) <;>
    field_simp [hn,hlam] <;> ring

theorem centered_integral_formula12 (m : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    centeredIntegral12 m lam = (m:ℂ)/(((m:ℂ)+1)*lam)*
      ((1+lam/(m:ℂ))^(m+1)-(1-lam)^(m+1)) := by
  have hn : (m:ℂ)+1 ≠ 0 := degree_complex_ne_zero m
  have hc : Continuous (fun t : ℝ => (1-(t:ℂ)*lam)^m) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1/(m:ℝ)) (b := 1)
    (fun t _ => centered_primitive_deriv12 m lam hlam t)
    (hc.intervalIntegrable _ _)
  have hcast : ((-1/(m:ℝ):ℝ):ℂ) = -1/(m:ℂ) := by push_cast <;> rfl
  unfold centeredIntegral12
  rw [hi, hcast]
  have he : 1-(-1/(m:ℂ))*lam=1+lam/(m:ℂ) := by ring
  rw [he]
  simp only [Complex.ofReal_one, one_mul]
  ring

theorem centered_integral_one12 (m : ℕ) (hm : 0 < m) :
    centeredIntegral12 m 1 = (1+1/(m:ℂ))^m := by
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hn : (m:ℂ)+1 ≠ 0 := degree_complex_ne_zero m
  rw [centered_integral_formula12 m 1 one_ne_zero]
  simp only [mul_one, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero, pow_succ]
  have he : (m:ℂ)/((m:ℂ)+1)*(1+1/(m:ℂ)) = 1 := by field_simp [hmC,hn] <;> ring
  calc
    _ = (1+1/(m:ℂ))^m * ((m:ℂ)/((m:ℂ)+1)*(1+1/(m:ℂ))) := by ring
    _ = _ := by rw [he,mul_one]

-- Logarithmic derivative of a product of linear factors at zero.
-- The proof uses the already-formalized product derivative, not a new axiom.
theorem product_derivative_zero12 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    (Polynomial.derivative (∏ i, (Polynomial.X-Polynomial.C (z i)))).eval 0 =
      -(∑ i, (z i)⁻¹) * (∏ i, -z i) := by
  rw [derivative_finset_linear8B Finset.univ z]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (∏ j ∈ Finset.univ.erase i, -z j)*(-z i) = ∏ j, -z j :=
    Finset.prod_erase_mul _ _ hi
  rw [← hp]
  have hne : -z i ≠ 0 := neg_ne_zero.mpr (hz i)
  field_simp [hz i]
  <;> ring

theorem logarithmic_derivative_roots12 {m : ℕ} (a : ℂ) (y : Fin m → ℂ)
    (ha : a ≠ 0) (hy : ∀ i, y i ≠ 0) :
    (∑ i, (y i)⁻¹) = -(targetPolynomial a y).derivative.eval 0 /
      (targetPolynomial a y).eval 0 - a⁻¹ := by
  let z := allRoots8 a y
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [z, allRoots8_zero] using ha
    · simpa [z, allRoots8_succ] using hy j
  have hval : (targetPolynomial a y).eval 0 = ∏ i, -z i := by
    rw [target_as_full_product8]
    simp [z, Polynomial.eval_prod]
  have hne : (targetPolynomial a y).eval 0 ≠ 0 := by
    rw [hval]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hz i))
  have hp := product_derivative_zero12 z hz
  change (Polynomial.derivative (∏ i, (Polynomial.X-Polynomial.C (allRoots8 a y i)))).eval 0 =
      -(∑ i, (z i)⁻¹)*(∏ i, -z i) at hp
  rw [← target_as_full_product8 a y, ← hval] at hp
  have hs : (∑ i, (z i)⁻¹) = a⁻¹+∑ i, (y i)⁻¹ := by
    simp [z, Fin.sum_univ_succ, allRoots8_zero, allRoots8_succ]
  rw [hs] at hp
  have he : -(targetPolynomial a y).derivative.eval 0 /
      (targetPolynomial a y).eval 0 = a⁻¹+∑ i, (y i)⁻¹ := by
    apply (div_eq_iff hne).2
    rw [hp]
    ring
  rw [he]
  ring

/-! The integrated second-order remainder of Section 5.3, retaining the factor
    S = m V. Both the near-endpoint and complementary interval are treated.
    This section does not assume the desired integrated estimate. -/

set_option maxHeartbeats 2000000 in
theorem centered_base_bound12 (lam : ℂ) (t : ℝ)
    (hl : ‖lam-1‖ ≤ 1/4) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖1-(t:ℂ)*lam‖ ≤ 1-t/2 := by
  have he : 1-(t:ℂ)*lam = ((1-t:ℝ):ℂ)+(t:ℂ)*(1-lam) := by push_cast; ring
  rw [he]
  have hn : ‖1-lam‖ = ‖lam-1‖ := norm_sub_rev _ _
  calc
    _ ≤ ‖((1-t:ℝ):ℂ)‖ + ‖(t:ℂ)*(1-lam)‖ := norm_add_le _ _
    _ = 1-t+t*‖lam-1‖ := by rw [norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ 1-t), Complex.norm_of_nonneg ht, hn]
    _ ≤ 1-t/2 := by nlinarith only [mul_le_mul_of_nonneg_left hl ht, ht]

theorem centered_lam_bound12 (lam : ℂ) (hl : ‖lam-1‖ ≤ 1/4) : ‖lam‖ ≤ 2 := by
  have h : ‖lam‖ ≤ ‖lam-1‖+1 := by
    simpa using norm_add_le (lam-1) (1:ℂ)
  linarith

def centeredError12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ) (t : ℝ) : ℂ :=
  arrayF10 x t - (1-(t:ℂ)*lam)^m +
    (t:ℂ)^2/2 * arrayB10 (fun j => x j-lam) * (1-(t:ℂ)*lam)^(m-2)

theorem centeredError_continuous12 {m : ℕ} (x : Fin m → ℂ) (lam : ℂ) :
    Continuous (centeredError12 x lam) := by
  unfold centeredError12 arrayF10
  fun_prop

set_option maxHeartbeats 2000000 in
theorem centered_error_rewrite12 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (t : ℝ) (hn : 1-(t:ℂ)*lam ≠ 0) :
    centeredError12 x lam t =
      arrayF10 x t-(1-(t:ℂ)*lam)^m*
        (1+centeredQuadratic12 (fun j => x j-lam) ((t:ℂ)/(1-(t:ℂ)*lam))) := by
  let a := 1-(t:ℂ)*lam
  have ha : a ≠ 0 := hn
  have hm' : m-2+2=m := by omega
  have hp : a^m = a^(m-2)*a^2 := by rw [← pow_add,hm']
  unfold centeredError12 centeredQuadratic12
  change arrayF10 x t - a^m + (t:ℂ)^2/2*arrayB10 (fun j => x j-lam)*a^(m-2) = _
  change _ = arrayF10 x t-a^m*(1+(-(((t:ℂ)/a)^2/2))*arrayB10 (fun j => x j-lam))
  rw [hp]
  field_simp [ha] <;> ring

-- Local logarithmic estimate with all numerical constants explicit.
set_option maxHeartbeats 4000000 in
theorem centered_error_local_envelope12 {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → ℂ) (lam : ℂ) (t : ℝ)
    (hl : ‖lam-1‖ ≤ 1/4) (hs : ∑ j, (x j-lam) = 0)
    (hd : ∀ j, ‖x j-lam‖ ≤ 4) (hS : arrayS10 (fun j => x j-lam) ≤ (m:ℝ))
    (ht : |t| ≤ 1/32) (ht' : -1/(m:ℝ) ≤ t) :
    ‖centeredError12 x lam t‖ ≤
      Real.exp (3-(m:ℝ)*|t|/4) *
        (64*arrayS10 (fun j => x j-lam)*|t|^3+
          16*(arrayS10 (fun j => x j-lam))^2*|t|^4) := by
  let d : Fin m → ℂ := fun j => x j-lam
  let S := arrayS10 d
  let a := 1-(t:ℂ)*lam
  let z := (t:ℂ)/a
  let U := ‖z‖^2/2*S
  let W := 2*‖z‖^3*4*S
  have hS0 : 0 ≤ S := arrayS_nonneg10 d
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl2 := centered_lam_bound12 lam hl
  have hta : 0 ≤ |t| := abs_nonneg _
  have htl : ‖(t:ℂ)*lam‖ ≤ 2*|t| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hl2 hta).trans_eq (mul_comm _ _)
  have hamin : 1/2 ≤ ‖a‖ := by
    have htri : ‖(1:ℂ)‖ ≤ ‖a‖+‖(t:ℂ)*lam‖ := by
      have hh := norm_add_le (1-(t:ℂ)*lam) ((t:ℂ)*lam)
      rw [sub_add_cancel] at hh
      exact hh
    simp only [norm_one] at htri
    linarith
  have ha : a ≠ 0 := by intro h; rw [h,norm_zero] at hamin; norm_num at hamin
  have hz : ‖z‖ ≤ 2*|t| := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    apply (div_le_iff₀ (show 0 < ‖a‖ by linarith)).2
    nlinarith only [mul_nonneg hta (show 0 ≤ 2*‖a‖-1 by linarith)]
  have hzsmall (j : Fin m) : ‖z*d j‖ ≤ 1/2 := by
    rw [norm_mul]
    have hh := mul_le_mul hz (hd j) (norm_nonneg _) (by positivity : 0 ≤ 2*|t|)
    linarith
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hU : U ≤ 2*S*|t|^2 := by
    have hp : ‖z‖^2 ≤ (2*|t|)^2 := by gcongr
    dsimp [U]
    calc
      _ ≤ (2*|t|)^2/2*S := by gcongr
      _ = _ := by ring
  have hW : W ≤ 64*S*|t|^3 := by
    have hp : ‖z‖^3 ≤ (2*|t|)^3 := by gcongr
    dsimp [W]
    calc
      _ ≤ 2*(2*|t|)^3*4*S := by gcongr
      _ = _ := by ring
  have hUW : U+W ≤ 4*S*|t|^2 := by
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 64*S*|t|^2 by positivity)
    nlinarith only [hU,hW,hh]
  have hUWsq : (U+W)^2 ≤ 16*S^2*|t|^4 := by
    calc
      _ ≤ (4*S*|t|^2)^2 := by gcongr
      _ = _ := by ring
  have hE1 : 1 ≤ Real.exp (U+W) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (add_nonneg hU0 hW0)
  have hE2 : W+(U+W)^2*Real.exp (U+W) ≤
      (64*S*|t|^3+16*S^2*|t|^4)*Real.exp (U+W) := by
    calc
      _ ≤ (W+(U+W)^2)*Real.exp (U+W) := by
        nlinarith only [mul_le_mul_of_nonneg_left hE1 hW0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hW hUWsq) (Real.exp_pos _).le
  have hExp : ‖a‖^m*Real.exp (U+W) ≤ Real.exp (3-(m:ℝ)*|t|/4) := by
    have hUW' : U+W ≤ (m:ℝ)*|t|/8 := by
      have h₁ := mul_le_mul_of_nonneg_right hS (show 0 ≤ 4*|t|^2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*(m:ℝ)*|t| by positivity)
      nlinarith only [hUW,h₁,h₂]
    by_cases hpos : 0 ≤ t
    · have ht1 : t ≤ 1 := by linarith [abs_of_nonneg hpos ▸ ht]
      have hb : ‖a‖ ≤ Real.exp (-t/2) := by
        exact (centered_base_bound12 lam t hl hpos ht1).trans (by linarith [Real.add_one_le_exp (-t/2)])
      have hp : ‖a‖^m ≤ (Real.exp (-t/2))^m := by gcongr
      rw [← Real.exp_nat_mul] at hp
      calc
        _ ≤ Real.exp ((m:ℝ)*(-t/2))*Real.exp (U+W) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = Real.exp ((m:ℝ)*(-t/2)+(U+W)) := (Real.exp_add _ _).symm
        _ ≤ _ := by
          rw [abs_of_nonneg hpos] at hUW' ⊢
          exact Real.exp_le_exp.mpr (by nlinarith only [hUW',mul_nonneg hmR.le hpos])
    · have hb : ‖a‖ ≤ Real.exp (2*|t|) := by
        have hn : ‖a‖ ≤ 1+2*|t| := by
          exact (norm_sub_le (1:ℂ) ((t:ℂ)*lam)).trans (by simpa only [norm_one] using add_le_add_left htl 1)
        exact hn.trans (by linarith [Real.add_one_le_exp (2*|t|)])
      have hp : ‖a‖^m ≤ (Real.exp (2*|t|))^m := by gcongr
      rw [← Real.exp_nat_mul] at hp
      have hneg : t ≤ 0 := le_of_not_ge hpos
      have hmt : (m:ℝ)*|t| ≤ 1 := by
        rw [abs_of_nonpos hneg]
        have h' : -t ≤ 1/(m:ℝ) := by
          rw [neg_div] at ht'
          linarith only [ht']
        have hh := (le_div_iff₀ hmR).1 h'
        simpa only [mul_comm] using hh
      calc
        _ ≤ Real.exp ((m:ℝ)*(2*|t|))*Real.exp (U+W) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = Real.exp ((m:ℝ)*(2*|t|)+(U+W)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hUW',hmt])
  rw [centered_error_rewrite12 hm x lam t ha]
  have hh := centered_local_error12 x lam t 4 hs (by norm_num) hd ha hzsmall
  change ‖arrayF10 x t-a^m*(1+centeredQuadratic12 d z)‖ ≤ _
  calc
    _ ≤ ‖a‖^m*(W+(U+W)^2*Real.exp (U+W)) := hh
    _ ≤ ‖a‖^m*((64*S*|t|^3+16*S^2*|t|^4)*Real.exp (U+W)) := mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = (‖a‖^m*Real.exp (U+W))*(64*S*|t|^3+16*S^2*|t|^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (by positivity)

-- The exponential Taylor series turns polynomial factors into a uniform
-- integrable envelope without losing the factor S.
theorem power_exp_envelope12 (p : ℕ) (r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v) :
    v^p*Real.exp (-r*v) ≤ ((p.factorial:ℝ)/r^p) := by
  have hh := Real.pow_div_factorial_le_exp (r*v) (mul_nonneg hr.le hv) p
  have hp : 0 < (p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
  have h := (div_le_iff₀ hp).1 hh
  rw [mul_pow] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-r*v)).le
  have he : Real.exp (r*v)*Real.exp (-r*v)=1 := by rw [← Real.exp_add, show r*v+(-r*v)=0 by ring,Real.exp_zero]
  calc
    _ = (r^p*(v^p*Real.exp (-r*v)))/r^p := by field_simp [hr.ne']
    _ ≤ (p.factorial:ℝ)/r^p := by
      apply (div_le_div_iff_of_pos_right (pow_pos hr p)).2
      calc
        _ = (r^p*v^p)*Real.exp (-r*v) := by ring
        _ ≤ (Real.exp (r*v)*(p.factorial:ℝ))*Real.exp (-r*v) := h'
        _ = _ := by rw [mul_right_comm,he,one_mul]

-- Explicit integration on the local interval. The polynomial factors are
-- absorbed into exp(-m t/8), and integration gives the extra 1/m.
set_option maxHeartbeats 2000000 in
theorem centered_error_local_integrated12 {m : ℕ} (hm : 32 ≤ m)
    (x : Fin m → ℂ) (lam : ℂ)
    (hl : ‖lam-1‖ ≤ 1/4) (hs : ∑ j, (x j-lam) = 0)
    (hd : ∀ j, ‖x j-lam‖ ≤ 4) (hS : arrayS10 (fun j => x j-lam) ≤ (m:ℝ)) :
    ‖(m:ℂ)*∫ t in (-1/(m:ℝ))..(1/32:ℝ), centeredError12 x lam t‖ ≤
      (Real.exp 4 * (8*(64*6*8^3+16*24*8^4))) *
        arrayS10 (fun j => x j-lam)/(m:ℝ)^3 := by
  let S := arrayS10 (fun j => x j-lam)
  let M : ℝ := m
  let c : ℝ := M/8
  let K : ℝ := 64*6*8^3+16*24*8^4
  let a : ℝ := -1/M
  let b : ℝ := 1/32
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < m by omega)
  have hM32 : 32 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hc : 0 < c := by dsimp [c]; positivity
  have hS0 : 0 ≤ S := arrayS_nonneg10 _
  have hS' : S ≤ M := hS
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hab : a ≤ b := by
    change -1/M ≤ (1:ℝ)/32
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hM.le).trans (by norm_num)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖centeredError12 x lam t‖ ≤ Real.exp 3 * (K*S/M^3) * Real.exp (-c*t) := by
    have hat : |t| ≤ 1/32 := by
      apply abs_le.mpr
      constructor
      · have h : 1/M ≤ 1/32 := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hM (by norm_num : (0:ℝ)<32)).2 hM32
        have htlow : -(1/M) ≤ t := by simpa only [a,neg_div] using ht.1
        linarith only [htlow,h]
      · exact ht.2
    have hlocal := centered_error_local_envelope12 (show 2 ≤ m by omega) x lam t hl hs hd hS hat ht.1
    change ‖centeredError12 x lam t‖ ≤ Real.exp 3 * (K*S/M^3)*Real.exp (-c*t)
    have h3 := power_exp_envelope12 3 c |t| hc (abs_nonneg _)
    have h4 := power_exp_envelope12 4 c |t| hc (abs_nonneg _)
    have h3' : |t|^3*Real.exp (-c*|t|) ≤ 6*8^3/M^3 := by
      convert h3 using 1 <;> (norm_num [c] <;> ring)
    have h4' : |t|^4*Real.exp (-c*|t|) ≤ 24*8^4/M^4 := by
      convert h4 using 1 <;> (norm_num [c] <;> ring)
    have hSS : S^2/M^4 ≤ S/M^3 := by
      apply (div_le_iff₀ (pow_pos hM 4)).2
      have he : S/M^3*M^4 = S*M := by field_simp [hM.ne'] <;> ring
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left hS' hS0]
    have hpoly : (64*S*|t|^3+16*S^2*|t|^4)*Real.exp (-c*|t|) ≤ K*S/M^3 := by
      dsimp [K]
      have h₃ := mul_le_mul_of_nonneg_left h3' (show 0 ≤ 64*S by positivity)
      have h₄ := mul_le_mul_of_nonneg_left h4' (show 0 ≤ 16*S^2 by positivity)
      have h₅ := mul_le_mul_of_nonneg_left hSS (show 0 ≤ (16*24*8^4:ℝ) by norm_num)
      calc
        _ = 64*S*(|t|^3*Real.exp (-c*|t|))+16*S^2*(|t|^4*Real.exp (-c*|t|)) := by ring
        _ ≤ 64*S*(6*8^3/M^3)+16*S^2*(24*8^4/M^4) := add_le_add h₃ h₄
        _ = (64*6*8^3)*(S/M^3)+(16*24*8^4)*(S^2/M^4) := by ring
        _ ≤ (64*6*8^3)*(S/M^3)+(16*24*8^4)*(S/M^3) := add_le_add_left h₅ _
        _ = _ := by ring
    have he : Real.exp (3-M*|t|/4) = Real.exp 3*Real.exp (-c*|t|)*Real.exp (-c*|t|) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; dsimp [c]; ring
    have hdec : Real.exp (-c*|t|) ≤ Real.exp (-c*t) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_abs_self t) hc.le
      linarith
    calc
      _ ≤ Real.exp (3-M*|t|/4)*(64*S*|t|^3+16*S^2*|t|^4) := hlocal
      _ = Real.exp 3*((64*S*|t|^3+16*S^2*|t|^4)*Real.exp (-c*|t|))*Real.exp (-c*|t|) := by rw [he]; ring
      _ ≤ _ := by gcongr
  have hf := centeredError_continuous12 x lam
  have hi : (∫ t in a..b, ‖centeredError12 x lam t‖) ≤
      ∫ t in a..b, Real.exp 3*(K*S/M^3)*Real.exp (-c*t) := by
    apply intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t : ℝ => Real.exp 3*(K*S/M^3)*Real.exp (-c*t))).intervalIntegrable _ _)
    exact hpoint
  have hprimitive : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-c*u)/(-c)) (Real.exp (-c*t)) t := by
    intro t
    have hh := (((hasDerivAt_id t).const_mul (-c)).exp).div_const (-c)
    convert hh using 1 <;> (simp [hc.ne'] <;> ring)
  have hI : (∫ t in a..b, Real.exp (-c*t)) = (Real.exp (-c*b)-Real.exp (-c*a))/(-c) := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ => hprimitive t) ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-c*t))).intervalIntegrable _ _)
    rw [hh]; ring
  have ha' : -c*a=1/8 := by dsimp [c,a]; field_simp [hM.ne'] <;> ring
  have he : (∫ t in a..b, Real.exp (-c*t)) ≤ Real.exp 1/c := by
    rw [hI,ha',show (Real.exp (-c*b)-Real.exp (1/8))/(-c) = (Real.exp (1/8)-Real.exp (-c*b))/c by ring]
    apply (div_le_div_iff_of_pos_right hc).2
    linarith [Real.exp_pos (-c*b),Real.exp_le_exp.mpr (by norm_num : (1/8:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_const_mul] at hi
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := centeredError12 x lam) hab
  change ‖(m:ℂ)*∫ t in a..b, centeredError12 x lam t‖ ≤ _
  rw [norm_mul,Complex.norm_natCast]
  change M*‖∫ t in a..b, centeredError12 x lam t‖ ≤ _
  calc
    _ ≤ M*(∫ t in a..b, ‖centeredError12 x lam t‖) := mul_le_mul_of_nonneg_left hn hM.le
    _ ≤ M*(Real.exp 3*(K*S/M^3)*(∫ t in a..b, Real.exp (-c*t))) := mul_le_mul_of_nonneg_left hi hM.le
    _ ≤ M*(Real.exp 3*(K*S/M^3)*(Real.exp 1/c)) := by gcongr
    _ = _ := by
      change _ = Real.exp 4*(8*K)*S/M^3
      rw [show (4:ℝ)=3+1 by norm_num,Real.exp_add]
      dsimp [c]
      field_simp [hM.ne'] <;> ring

-- The far interval is treated by the interpolation G_s of the manuscript.
-- The following two derivatives are valid even when factors vanish.
def affineProduct12 {ι : Type*} (I : Finset ι) (a b : ι → ℂ) (s : ℝ) : ℂ :=
  ∏ j ∈ I, (a j+(s:ℂ)*b j)

def affineProductD12 {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a b : ι → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ I, affineProduct12 (I.erase j) a b s * b j

def affineProductDD12 {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a b : ι → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ I, affineProductD12 (I.erase j) a b s * b j

theorem affineProduct_deriv12 {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a b : ι → ℂ) (s : ℝ) :
    HasDerivAt (affineProduct12 I a b) (affineProductD12 I a b s) s := by
  have hd (j : ι) : HasDerivAt (fun u : ℂ => a j+u*b j) (b j) (s:ℂ) := by
    simpa using ((hasDerivAt_id' (s:ℂ)).mul_const (b j)).const_add (a j)
  have hp := (HasDerivAt.fun_finset_prod (u := I) (fun j _ => hd j)).comp_ofReal
  simpa only [affineProduct12,affineProductD12,smul_eq_mul,Function.comp_def] using hp

theorem affineProductD_deriv12 {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a b : ι → ℂ) (s : ℝ) :
    HasDerivAt (affineProductD12 I a b) (affineProductDD12 I a b s) s := by
  unfold affineProductD12 affineProductDD12
  exact HasDerivAt.fun_sum (fun j _ => (affineProduct_deriv12 (I.erase j) a b s).mul_const (b j))

-- Erasing a single term from a sum of numbers bounded below by -1
-- increases it by at most one. This replaces the deleted-factor AM-GM.
theorem erase_sum_upper12 {ι : Type*} [DecidableEq ι] (I : Finset ι) (j : ι)
    (v : ι → ℝ) (hv : ∀ i, -1 ≤ v i) :
    (∑ i ∈ I.erase j, v i) ≤ (∑ i ∈ I, v i)+1 := by
  by_cases hj : j ∈ I
  · have h := Finset.sum_erase_add I v hj
    linarith only [h,hv j]
  · rw [Finset.erase_eq_of_notMem hj]
    linarith

theorem finite_product_exp12 {ι : Type*} (I : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ I, f i‖ ≤ Real.exp (∑ i ∈ I, (‖f i‖-1)) := by
  rw [norm_prod,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by linarith [Real.add_one_le_exp (‖f i‖-1)])

-- Pointwise bound on each deleted-two-factor product on the far interval.
set_option maxHeartbeats 2000000 in
theorem centered_deleted_two12 {m : ℕ} (d : Fin m → ℂ) (lam : ℂ) (t s : ℝ)
    (hl : ‖lam-1‖ ≤ 1/4) (hsum : (∑ j, ‖d j‖) ≤ (m:ℝ)/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i j : Fin m) :
    ‖affineProduct12 ((Finset.univ.erase i).erase j)
      (fun _ => 1-(t:ℂ)*lam) (fun k => -(t:ℂ)*d k) s‖ ≤
        Real.exp (2-(m:ℝ)*t/2) := by
  let f : Fin m → ℂ := fun k => (1-(t:ℂ)*lam)+(s:ℂ)*(-(t:ℂ)*d k)
  let v : Fin m → ℝ := fun k => ‖f k‖-1
  have hv (k : Fin m) : -1 ≤ v k := by dsimp [v]; linarith [norm_nonneg (f k)]
  have hpoint (k : Fin m) : v k ≤ -3*t/4+t*‖d k‖ := by
    dsimp [v,f]
    have hbase : ‖1-(t:ℂ)*lam‖ ≤ 1-3*t/4 := by
      have he : 1-(t:ℂ)*lam = ((1-t:ℝ):ℂ)+(t:ℂ)*(1-lam) := by push_cast; ring
      rw [he]
      have hh := norm_add_le (((1-t:ℝ):ℂ)) ((t:ℂ)*(1-lam))
      rw [norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ 1-t),Complex.norm_of_nonneg ht,norm_sub_rev (1:ℂ) lam] at hh
      nlinarith only [hh,mul_le_mul_of_nonneg_left hl ht]
    have hh := norm_add_le (1-(t:ℂ)*lam) ((s:ℂ)*(-(t:ℂ)*d k))
    have hnorm : ‖(s:ℂ)*(-(t:ℂ)*d k)‖ ≤ t*‖d k‖ := by
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg hs,Complex.norm_of_nonneg ht]
      simpa using mul_le_mul_of_nonneg_right hs' (mul_nonneg ht (norm_nonneg (d k)))
    linarith only [hh,hbase,hnorm]
  have htotal : (∑ k, v k) ≤ -(m:ℝ)*t/2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpoint k)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hsum ht]
  have hi := erase_sum_upper12 Finset.univ i v hv
  have hj := erase_sum_upper12 (Finset.univ.erase i) j v hv
  unfold affineProduct12
  change ‖∏ k ∈ (Finset.univ.erase i).erase j, f k‖ ≤ _
  apply (finite_product_exp12 _ f).trans
  apply Real.exp_le_exp.mpr
  change (∑ k ∈ (Finset.univ.erase i).erase j, v k) ≤ _
  linarith only [hi,hj,htotal]

-- Bound each coefficient by S rather than assuming all deviations have
-- comparable sizes. This coarse m^2 S bound is enough exponentially far away.
theorem centered_single_square12 {m : ℕ} (d : Fin m → ℂ) (i : Fin m) :
    ‖d i‖^2 ≤ arrayS10 d := by
  unfold arrayS10
  exact Finset.single_le_sum (f := fun j => ‖d j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

set_option maxHeartbeats 2000000 in
theorem centered_interp_second_bound12 {m : ℕ} (d : Fin m → ℂ) (lam : ℂ) (t s : ℝ)
    (hl : ‖lam-1‖ ≤ 1/4) (hsum : (∑ j, ‖d j‖) ≤ (m:ℝ)/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖affineProductDD12 Finset.univ (fun _ => 1-(t:ℂ)*lam) (fun k => -(t:ℂ)*d k) s‖ ≤
      (m:ℝ)^2*arrayS10 d*Real.exp (2-(m:ℝ)*t/2) := by
  let S := arrayS10 d
  let a : Fin m → ℂ := fun _ => 1-(t:ℂ)*lam
  let b : Fin m → ℂ := fun k => -(t:ℂ)*d k
  let E := Real.exp (2-(m:ℝ)*t/2)
  have hS : 0 ≤ S := arrayS_nonneg10 d
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hb (i : Fin m) : ‖b i‖ ≤ ‖d i‖ := by
    dsimp [b]; rw [norm_mul,norm_neg,Complex.norm_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_right ht' (norm_nonneg (d i))
  have hterm (i j : Fin m) :
      ‖affineProduct12 ((Finset.univ.erase i).erase j) a b s * b j * b i‖ ≤ S*E := by
    rw [norm_mul,norm_mul]
    have hp : ‖affineProduct12 ((Finset.univ.erase i).erase j) a b s‖ ≤ E :=
      centered_deleted_two12 d lam t s hl hsum ht ht' hs hs' i j
    have hbb : ‖b j‖*‖b i‖ ≤ S := by
      have hh := mul_le_mul (hb j) (hb i) (norm_nonneg _) (norm_nonneg _)
      have hsi := centered_single_square12 d i
      have hsj := centered_single_square12 d j
      change ‖d i‖^2 ≤ S at hsi
      change ‖d j‖^2 ≤ S at hsj
      nlinarith only [hh,hsi,hsj,sq_nonneg (‖d i‖-‖d j‖)]
    calc
      _ = ‖affineProduct12 ((Finset.univ.erase i).erase j) a b s‖*(‖b j‖*‖b i‖) := by ring
      _ ≤ E*S := mul_le_mul hp hbb (by positivity) hE
      _ = _ := by ring
  have hinner (i : Fin m) : ‖affineProductD12 (Finset.univ.erase i) a b s*b i‖ ≤ (m:ℝ)*(S*E) := by
    unfold affineProductD12
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖affineProduct12 ((Finset.univ.erase i).erase j) a b s*b j*b i‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ.erase i : Finset (Fin m)), S*E := Finset.sum_le_sum (fun j _ => hterm i j)
      _ ≤ ∑ _j : Fin m, S*E := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mul_nonneg hS hE)
      _ = _ := by simp [nsmul_eq_mul]
  change ‖affineProductDD12 Finset.univ a b s‖ ≤ (m:ℝ)^2*S*E
  unfold affineProductDD12
  calc
    _ ≤ ∑ i, ‖affineProductD12 (Finset.univ.erase i) a b s*b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, (m:ℝ)*(S*E) := Finset.sum_le_sum (fun i _ => hinner i)
    _ = _ := by simp [nsmul_eq_mul]; ring

-- Since G'(0)=0, two mean-value inequalities give a quadratic remainder.
set_option maxHeartbeats 2000000 in
theorem centered_far_product_difference12 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (t : ℝ) (hl : ‖lam-1‖ ≤ 1/4)
    (hmean : ∑ j, (x j-lam) = 0) (hsum : (∑ j, ‖x j-lam‖) ≤ (m:ℝ)/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖arrayF10 x t-(1-(t:ℂ)*lam)^m‖ ≤
      (m:ℝ)^2*arrayS10 (fun j => x j-lam)*Real.exp (2-(m:ℝ)*t/2) := by
  let d : Fin m → ℂ := fun j => x j-lam
  let a : Fin m → ℂ := fun _ => 1-(t:ℂ)*lam
  let b : Fin m → ℂ := fun k => -(t:ℂ)*d k
  let G := affineProduct12 Finset.univ a b
  let G' := affineProductD12 Finset.univ a b
  let G'' := affineProductDD12 Finset.univ a b
  let K := (m:ℝ)^2*arrayS10 d*Real.exp (2-(m:ℝ)*t/2)
  let I := Icc (0:ℝ) 1
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sq_nonneg _) (arrayS_nonneg10 d)) (Real.exp_nonneg _)
  have h0 : (0:ℝ) ∈ I := by simp [I]
  have h1 : (1:ℝ) ∈ I := by simp [I]
  have hc : Convex ℝ I := convex_Icc _ _
  have hD0 : G' 0 = 0 := by
    have hsum0 : (∑ k, b k) = 0 := by
      dsimp [b,d]; rw [← Finset.mul_sum,hmean,mul_zero]
    unfold G' affineProductD12 affineProduct12
    simp only [Complex.ofReal_zero,zero_mul,add_zero]
    have he (i : Fin m) : (∏ _j ∈ (Finset.univ.erase i : Finset (Fin m)), (1-(t:ℂ)*lam)) = (1-(t:ℂ)*lam)^(m-1) := by
      rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    dsimp only [a]
    simp_rw [he]
    rw [← Finset.mul_sum,hsum0,mul_zero]
  have hD : ∀ s ∈ I, HasDerivWithinAt G (G' s) I s :=
    fun s _ => (affineProduct_deriv12 Finset.univ a b s).hasDerivWithinAt
  have hDD : ∀ s ∈ I, HasDerivWithinAt G' (G'' s) I s :=
    fun s _ => (affineProductD_deriv12 Finset.univ a b s).hasDerivWithinAt
  have hb : ∀ s ∈ I, ‖G'' s‖ ≤ K := by
    intro s hs
    exact centered_interp_second_bound12 d lam t s hl hsum ht ht' hs.1 hs.2
  have hG' : ∀ s ∈ I, ‖G' s‖ ≤ K := by
    intro s hs
    have hh := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hDD hb h0 hs
    rw [hD0,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at hh
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_left hs.2 hK)
  have hG := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hD hG' h0 h1
  have hG0 : G 0 = (1-(t:ℂ)*lam)^m := by simp [G,affineProduct12,a]
  have hG1 : G 1 = arrayF10 x t := by
    unfold G affineProduct12 arrayF10
    apply Finset.prod_congr rfl
    intro j _
    simp only [a,b,d,Complex.ofReal_one,one_mul]
    ring
  rw [hG0,hG1,sub_zero,norm_one,mul_one] at hG
  exact hG

set_option maxHeartbeats 2000000 in
theorem centered_error_far_envelope12 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (t : ℝ) (hl : ‖lam-1‖ ≤ 1/4)
    (hmean : ∑ j, (x j-lam) = 0) (hsum : (∑ j, ‖x j-lam‖) ≤ (m:ℝ)/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖centeredError12 x lam t‖ ≤
      ((m:ℝ)^2+1)*arrayS10 (fun j => x j-lam)*Real.exp (2-(m:ℝ)*t/2) := by
  let d : Fin m → ℂ := fun j => x j-lam
  let S := arrayS10 d
  let a := 1-(t:ℂ)*lam
  let E := Real.exp (2-(m:ℝ)*t/2)
  have hS : 0 ≤ S := arrayS_nonneg10 d
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hb : ‖a‖ ≤ Real.exp (-t/2) :=
    (centered_base_bound12 lam t hl ht ht').trans (by linarith [Real.add_one_le_exp (-t/2)])
  have hp : ‖a‖^(m-2) ≤ E := by
    calc
      _ ≤ (Real.exp (-t/2))^(m-2) := by gcongr
      _ = Real.exp (((m-2:ℕ):ℝ)*(-t/2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hm]
        dsimp [E]
        nlinarith only [ht']
  have hq : ‖(t:ℂ)^2/2*arrayB10 d*a^(m-2)‖ ≤ S*E := by
    rw [norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_of_nonneg ht,show ‖(2:ℂ)‖=2 by norm_num]
    have htf : t^2/2 ≤ 1 := by nlinarith only [mul_nonneg ht (show 0 ≤ 1-t by linarith),ht']
    calc
      _ ≤ 1*S*E := by gcongr; exact arrayB_norm10 d
      _ = _ := by ring
  have hf := centered_far_product_difference12 hm x lam t hl hmean hsum ht ht'
  unfold centeredError12
  change ‖(arrayF10 x t-a^m)+(t:ℂ)^2/2*arrayB10 d*a^(m-2)‖ ≤ _
  calc
    _ ≤ ‖arrayF10 x t-a^m‖+‖(t:ℂ)^2/2*arrayB10 d*a^(m-2)‖ := norm_add_le _ _
    _ ≤ (m:ℝ)^2*S*E+S*E := add_le_add hf hq
    _ = _ := by ring

set_option maxHeartbeats 3000000 in
theorem centered_error_far_integrated12 {m : ℕ} (hm : 32 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (hl : ‖lam-1‖ ≤ 1/4)
    (hmean : ∑ j, (x j-lam) = 0) (hsum : (∑ j, ‖x j-lam‖) ≤ (m:ℝ)/4) :
    ‖(m:ℂ)*∫ t in (1/32:ℝ)..1, centeredError12 x lam t‖ ≤
      (2*Real.exp 2*720*64^6)*arrayS10 (fun j => x j-lam)/(m:ℝ)^3 := by
  let M : ℝ := m
  let S := arrayS10 (fun j => x j-lam)
  let K := (M^2+1)*S*Real.exp (2-M/64)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < m by omega)
  have hM1 : 1 ≤ M := by dsimp [M]; exact_mod_cast (show 1 ≤ m by omega)
  have hS : 0 ≤ S := arrayS_nonneg10 _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi : (∫ t in (1/32:ℝ)..1, ‖centeredError12 x lam t‖) ≤ ∫ _t in (1/32:ℝ)..1, K := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((centeredError_continuous12 x lam).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have he := centered_error_far_envelope12 (show 2 ≤ m by omega) x lam t hl hmean hsum ht0 ht.2
    apply he.trans
    dsimp [K,M,S]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ht.1 hM.le]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hi' : (∫ t in (1/32:ℝ)..1, ‖centeredError12 x lam t‖) ≤ K := by linarith only [hi,hK]
  have hexp := power_exp_envelope12 6 (1/64) M (by norm_num) hM.le
  have hexp' : M^6*Real.exp (-M/64) ≤ (720*64^6:ℝ) := by
    have he : -(1/64:ℝ)*M = -M/64 := by ring
    rw [he] at hexp
    norm_num [Nat.factorial] at hexp ⊢ <;> exact hexp
  have hM2 : M^2+1 ≤ 2*M^2 := by nlinarith only [mul_nonneg (show 0 ≤ M+1 by linarith) (show 0 ≤ M-1 by linarith)]
  rw [norm_mul,Complex.norm_natCast]
  change M*‖∫ t in (1/32:ℝ)..1, centeredError12 x lam t‖ ≤ _
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := centeredError12 x lam) (show (1/32:ℝ) ≤ 1 by norm_num)
  calc
    _ ≤ M*(∫ t in (1/32:ℝ)..1, ‖centeredError12 x lam t‖) := mul_le_mul_of_nonneg_left hn hM.le
    _ ≤ M*K := mul_le_mul_of_nonneg_left hi' hM.le
    _ ≤ M*(2*M^2*S*Real.exp (2-M/64)) := by dsimp [K]; gcongr
    _ = (2*Real.exp 2*S/M^3)*(M^6*Real.exp (-M/64)) := by
      rw [show 2-M/64 = 2+(-M/64) by ring,Real.exp_add]; field_simp [hM.ne'] <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hexp' (show 0 ≤ 2*Real.exp 2*S/M^3 by positivity)
      convert h using 1 <;> ring

-- Full interval: the statement does not assume either of the two integral
-- bounds. The factor S is present even for S=0, as needed for stability.
set_option maxHeartbeats 3000000 in
theorem centered_error_full_integrated12 {m : ℕ} (hm : 32 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (hl : ‖lam-1‖ ≤ 1/4) (hmean : ∑ j, (x j-lam) = 0)
    (hd : ∀ j, ‖x j-lam‖ ≤ 4)
    (hS : arrayS10 (fun j => x j-lam) ≤ (m:ℝ))
    (hsum : (∑ j, ‖x j-lam‖) ≤ (m:ℝ)/4) :
    ‖(m:ℂ)*∫ t in (-1/(m:ℝ))..1, centeredError12 x lam t‖ ≤
      (Real.exp 4 * (8*(64*6*8^3+16*24*8^4)) + 2*Real.exp 2*720*64^6)*
        arrayS10 (fun j => x j-lam)/(m:ℝ)^3 := by
  have hlocal := centered_error_local_integrated12 hm x lam hl hmean hd hS
  have hfar := centered_error_far_integrated12 hm x lam hl hmean hsum
  have hc := centeredError_continuous12 x lam
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1/(m:ℝ)) (1/32:ℝ)) (hc.intervalIntegrable (1/32:ℝ) 1),mul_add]
  apply (norm_add_le _ _).trans
  convert add_le_add hlocal hfar using 1 <;> ring

-- Expanded integral form of the exact second-order approximation.
-- The correction is expressed as an integral of t^2 times a^(m-2),
-- equivalently C''(lambda)/(m^2(m-1)).
set_option maxHeartbeats 2000000 in
theorem centered_integral_second_order12 {m : ℕ} (hm : 32 ≤ m) (x : Fin m → ℂ)
    (lam : ℂ) (hl : ‖lam-1‖ ≤ 1/4) (hmean : ∑ j, (x j-lam) = 0)
    (hd : ∀ j, ‖x j-lam‖ ≤ 4)
    (hS : arrayS10 (fun j => x j-lam) ≤ (m:ℝ))
    (hsum : (∑ j, ‖x j-lam‖) ≤ (m:ℝ)/4) :
    ‖(m:ℂ)*(∫ t in (-1/(m:ℝ))..1, arrayF10 x t)-centeredIntegral12 m lam+
      (m:ℂ)/2*arrayB10 (fun j => x j-lam)*
        (∫ t in (-1/(m:ℝ))..1, (t:ℂ)^2*(1-(t:ℂ)*lam)^(m-2))‖ ≤
      (Real.exp 4 * (8*(64*6*8^3+16*24*8^4)) + 2*Real.exp 2*720*64^6)*
        arrayS10 (fun j => x j-lam)/(m:ℝ)^3 := by
  let d : Fin m → ℂ := fun j => x j-lam
  let a : ℝ := -1/(m:ℝ)
  let F := arrayF10 x
  let G : ℝ → ℂ := fun t => (1-(t:ℂ)*lam)^m
  let H : ℝ → ℂ := fun t => (t:ℂ)^2*(1-(t:ℂ)*lam)^(m-2)
  have hF : Continuous F := arrayF_continuous11 x
  have hG : Continuous G := by unfold G; fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have he : centeredError12 x lam = fun t => (F t-G t)+(arrayB10 d/2)*H t := by
    funext t; unfold centeredError12 F G H d; ring
  have hh := centered_error_full_integrated12 hm x lam hl hmean hd hS hsum
  have hHB : Continuous (fun t => (arrayB10 d/2)*H t) := continuous_const.mul hH
  rw [he,intervalIntegral.integral_add ((hF.sub hG).intervalIntegrable _ _) (hHB.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hh
  unfold centeredIntegral12
  convert hh using 2 <;> ring

-- Real part of the already-verified complex logarithmic remainder.
theorem log_norm_quadratic12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    |Real.log ‖1+z‖-z.re+(z^2).re/2| ≤ 2*‖z‖^3 := by
  have h := logResidual_bound10 (z := -z) (by simpa using hz)
  have hre := Complex.abs_re_le_norm (logResidual10 (-z))
  have he : (logResidual10 (-z)).re = Real.log ‖1+z‖-z.re+(z^2).re/2 := by
    unfold logResidual10
    simp only [sub_neg_eq_add,Complex.add_re,Complex.neg_re,Complex.log_re,neg_sq,
      show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    ring
  rw [he] at hre
  simpa only [norm_neg] using hre.trans h

theorem log_norm_small12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    |Real.log ‖1+z‖| ≤ 2*‖z‖ := by
  have h := log_norm_quadratic12 z hz
  have hre := Complex.abs_re_le_norm z
  have hsq := Complex.abs_re_le_norm (z^2)
  rw [norm_pow] at hsq
  have htri : |Real.log ‖1+z‖| ≤
      |Real.log ‖1+z‖-z.re+(z^2).re/2| + |z.re| + |(z^2).re|/2 := by
    calc
      _ = |(Real.log ‖1+z‖-z.re+(z^2).re/2+z.re)-(z^2).re/2| := by congr 1; ring
      _ ≤ |Real.log ‖1+z‖-z.re+(z^2).re/2+z.re|+|(z^2).re/2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Real.log ‖1+z‖-z.re+(z^2).re/2+z.re) (-((z^2).re/2))
      _ ≤ _ := by rw [abs_div,show |(2:ℝ)|=2 by norm_num]; linarith [abs_add_le (Real.log ‖1+z‖-z.re+(z^2).re/2) z.re]
  have hp : ‖z‖^2 ≤ ‖z‖/2 := by nlinarith only [mul_nonneg (norm_nonneg z) (show 0 ≤ 1/2-‖z‖ by linarith)]
  have hp3 : ‖z‖^3 ≤ ‖z‖^2/2 := by nlinarith only [mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ 1/2-‖z‖ by linarith)]
  linarith only [h,hre,hsq,htri,hp,hp3,norm_nonneg z]

private theorem real_pow_antitone12 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : x^b ≤ x^a := by
  have hp (n : ℕ) : x^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        x^n*x ≤ 1*x := mul_le_mul_of_nonneg_right ih hx0
        _ ≤ 1 := by simpa using hx1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hab
  rw [hk,pow_add]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp k) (pow_nonneg hx0 a)

theorem one_add_ne_zero_small12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1+z ≠ 0 := by
  intro h
  have he : z = -1 := by linear_combination h
  rw [he,norm_neg,norm_one] at hz
  norm_num at hz

-- The normalized centered integral can be expanded without Cauchy's
-- integral formula: its exact endpoint expression factors at lambda=1.
set_option maxHeartbeats 3000000 in
theorem centered_normalized_factor12 {m : ℕ} (hm : 2 ≤ m) (z : ℂ)
    (hz : ‖z‖ ≤ 1/4) :
    let r : ℝ := 1+1/(m:ℝ)
    let p : ℂ := 1+z/((m:ℂ)+1)
    let w : ℂ := -z/((r:ℂ)*p)
    centeredIntegral12 m (1+z) = (r:ℂ)^m*p^(m+1)*(1-w^(m+1))/(1+z) := by
  dsimp only
  let r : ℝ := 1+1/(m:ℝ)
  let p : ℂ := 1+z/((m:ℂ)+1)
  let w : ℂ := -z/((r:ℂ)*p)
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hnC := degree_complex_ne_zero m
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : 1 ≤ r := by
    dsimp [r]
    linarith only [div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hmR.le]
  have hrC : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hzn : ‖z/((m:ℂ)+1)‖ ≤ 1/2 := by
    rw [norm_div]
    have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using degree_norm m (1:ℂ)
    rw [hn]
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).2
    linarith
  have hp : p ≠ 0 := one_add_ne_zero_small12 _ hzn
  have h1z : 1+z ≠ 0 := one_add_ne_zero_small12 z (by linarith)
  have hrp : 1+(1+z)/(m:ℂ)=(r:ℂ)*p := by
    dsimp [r,p]; push_cast; field_simp [hmC,hnC] <;> ring
  have hrid : (m:ℂ)/((m:ℂ)+1)*(r:ℂ)=1 := by
    dsimp [r]; push_cast; field_simp [hmC,hnC] <;> ring
  have hw : (r:ℂ)*p*w = -z := by dsimp [w]; field_simp [hrC,hp]
  have hpow1 : ((r:ℂ)*p)^(m+1)=(r:ℂ)^m*(r:ℂ)*p^(m+1) := by
    rw [mul_pow,pow_succ (r:ℂ) m]
  have hpow2 : (-z)^(m+1)=((r:ℂ)^m*(r:ℂ)*p^(m+1))*w^(m+1) := by
    rw [← hw,mul_pow,hpow1]
  rw [centered_integral_formula12 m (1+z) h1z,hrp,show 1-(1+z)=-z by ring,hpow1,hpow2]
  change (m:ℂ)/(((m:ℂ)+1)*(1+z))*
      ((r:ℂ)^m*(r:ℂ)*p^(m+1)-(r:ℂ)^m*(r:ℂ)*p^(m+1)*w^(m+1)) = _
  calc
    _ = ((m:ℂ)/((m:ℂ)+1)*(r:ℂ))*((r:ℂ)^m*p^(m+1)*(1-w^(m+1))/(1+z)) := by field_simp [hnC,h1z] <;> ring
    _ = _ := by rw [hrid,one_mul]

-- Uniform finite lower bound for log(|C(lambda)| / C(1)).
-- A small fixed disk is enough; its size is deliberately conservative.
set_option maxHeartbeats 4000000 in
theorem centered_log_lower12 {m : ℕ} (hm : 2 ≤ m) (z : ℂ)
    (hz : ‖z‖ ≤ 1/240) :
    (1/4:ℝ)*z.re^2-z.im^2 ≤
      Real.log (‖centeredIntegral12 m (1+z)‖/(1+1/(m:ℝ))^m) := by
  let r : ℝ := 1+1/(m:ℝ)
  let N : ℝ := (m:ℝ)+1
  let p : ℂ := 1+z/(N:ℂ)
  let w : ℂ := -z/((r:ℂ)*p)
  have hmR : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hN : 3 ≤ N := by dsimp [N]; linarith
  have hNpos : 0 < N := by linarith
  have hr : 1 ≤ r := by dsimp [r]; have := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ (m:ℝ) by linarith); linarith
  have hrpos : 0 < r := by linarith
  have hnorm := norm_nonneg z
  have hsmall : ‖z‖ ≤ 1/4 := by linarith
  have hzN : ‖z/(N:ℂ)‖ = ‖z‖/N := by rw [norm_div,Complex.norm_of_nonneg hNpos.le]
  have hzN' : ‖z/(N:ℂ)‖ ≤ 1/2 := by rw [hzN]; exact (div_le_iff₀ hNpos).2 (by linarith)
  have hp : p ≠ 0 := one_add_ne_zero_small12 _ hzN'
  have h1z : 1+z ≠ 0 := one_add_ne_zero_small12 z (by linarith)
  have hpmin : 1/2 ≤ ‖p‖ := by
    have hh : ‖(1:ℂ)‖ ≤ ‖p‖+‖z/(N:ℂ)‖ := by simpa [p] using norm_sub_le p (z/(N:ℂ))
    simp only [norm_one] at hh
    linarith
  have hw : ‖w‖ ≤ 2*‖z‖ := by
    dsimp [w]
    rw [norm_div,norm_neg,norm_mul,Complex.norm_of_nonneg hrpos.le]
    have hprod : 1/2 ≤ r*‖p‖ := by nlinarith only [mul_le_mul_of_nonneg_right hr (norm_nonneg p),hpmin]
    apply (div_le_iff₀ (show 0 < r*‖p‖ by linarith)).2
    nlinarith only [mul_nonneg hnorm (show 0 ≤ 2*(r*‖p‖)-1 by linarith)]
  have hw1 : ‖w‖ ≤ 1 := by linarith
  have hwp : ‖w^(m+1)‖ ≤ 8*‖z‖^3 := by
    rw [norm_pow]
    calc
      _ ≤ ‖w‖^3 := real_pow_antitone12 ‖w‖ (norm_nonneg w) hw1 (by omega)
      _ ≤ (2*‖z‖)^3 := by gcongr
      _ = _ := by ring
  have hwp' : ‖-(w^(m+1))‖ ≤ 1/2 := by
    rw [norm_neg]
    have hcube : ‖z‖^3 ≤ (1/4:ℝ)^3 := by gcongr
    linarith
  have hwn : 1-w^(m+1) ≠ 0 := by simpa [sub_eq_add_neg] using one_add_ne_zero_small12 _ hwp'
  have hlast := log_norm_small12 (-(w^(m+1))) hwp'
  rw [← sub_eq_add_neg,norm_neg] at hlast
  have hlast' : |Real.log ‖1-w^(m+1)‖| ≤ 16*‖z‖^3 := by linarith
  have hfirst := log_norm_quadratic12 (z/(N:ℂ)) hzN'
  have hsecond := log_norm_quadratic12 z (by linarith)
  have hfirst' : |Real.log ‖p‖-z.re/N+(z^2).re/(2*N^2)| ≤ 2*(‖z‖/N)^3 := by
    have hpow : (z/(N:ℂ))^2 = z^2/((N^2:ℝ):ℂ) := by push_cast; rw [div_pow]
    rw [hzN,hpow,Complex.div_ofReal_re,Complex.div_ofReal_re] at hfirst
    convert hfirst using 1 <;> (dsimp [p]; ring)
  have hfirst'' : N*|Real.log ‖p‖-z.re/N+(z^2).re/(2*N^2)| ≤ 2*‖z‖^3 := by
    have hh := mul_le_mul_of_nonneg_left hfirst' hNpos.le
    apply hh.trans
    have hN2 : 1 ≤ N^2 := by nlinarith only [sq_nonneg (N-1),hN]
    have hprod : 2*‖z‖^3/N^2 ≤ 2*‖z‖^3 := by
      apply (div_le_iff₀ (sq_pos_of_pos hNpos)).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 2*‖z‖^3 by positivity)
    calc
      _ = 2*‖z‖^3/N^2 := by field_simp [hNpos.ne'] <;> ring
      _ ≤ _ := hprod
  have hNC : (N:ℂ) = (m:ℂ)+1 := by
    dsimp [N]
    push_cast <;> ring
  have hfactor : centeredIntegral12 m (1+z)=(r:ℂ)^m*p^(m+1)*(1-w^(m+1))/(1+z) := by
    simpa only [r,p,w,hNC] using centered_normalized_factor12 hm z hsmall
  have hlog : Real.log (‖centeredIntegral12 m (1+z)‖/r^m) =
      N*Real.log ‖p‖-Real.log ‖1+z‖+Real.log ‖1-w^(m+1)‖ := by
    rw [hfactor,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg hrpos.le]
    have he : r^m*‖p‖^(m+1)*‖1-w^(m+1)‖/‖1+z‖/r^m = ‖p‖^(m+1)*‖1-w^(m+1)‖/‖1+z‖ := by
      field_simp [hrpos.ne',norm_ne_zero_iff.mpr h1z] <;> ring
    rw [he,Real.log_div (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)) (norm_ne_zero_iff.mpr hwn)) (norm_ne_zero_iff.mpr h1z),
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)) (norm_ne_zero_iff.mpr hwn),Real.log_pow]
    dsimp [N]; push_cast; ring
  have hT1 := (abs_le.mp (show |N*(Real.log ‖p‖-z.re/N+(z^2).re/(2*N^2))| ≤ 2*‖z‖^3 by rw [abs_mul,abs_of_pos hNpos]; exact hfirst'' )).1
  have hT2 := (abs_le.mp hsecond).2
  have hT3 := (abs_le.mp hlast').1
  have hmain : (1-1/N)/2*(z^2).re-20*‖z‖^3 ≤ Real.log (‖centeredIntegral12 m (1+z)‖/r^m) := by
    rw [hlog]
    have he : N*(Real.log ‖p‖-z.re/N+(z^2).re/(2*N^2)) =
      N*Real.log ‖p‖-z.re+(z^2).re/(2*N) := by field_simp [hNpos.ne'] <;> ring
    rw [he] at hT1
    ring_nf at hT1 hT2 hT3 ⊢
    linarith only [hT1,hT2,hT3]
  have hr2 : (z^2).re = z.re^2-z.im^2 := by rw [pow_two,Complex.mul_re]; ring
  have hsq : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hc : 1/3 ≤ (1-1/N)/2 := by
    have hh : 1/N ≤ 1/3 := (div_le_iff₀ hNpos).2 (by linarith)
    linarith
  have hc' : (1-1/N)/2 ≤ 1/2 := by have := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hNpos.le; linarith
  have herror : 20*‖z‖^3 ≤ (1/12)*‖z‖^2 := by
    have hh := mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)
    nlinarith only [hh]
  rw [hr2] at hmain
  change _ ≤ Real.log (‖centeredIntegral12 m (1+z)‖/r^m)
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg z.re)
  have h2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg z.im)
  ring_nf at hmain herror hsq h1 h2 ⊢
  linarith only [hmain,herror,hsq,h1,h2,sq_nonneg z.im]

/-! Finite centroid estimates from the last part of the manuscript's
    bounded-scale stability argument. -/

theorem sum_abs_sq12 {m : ℕ} (r : Fin m → ℝ) :
    (∑ j, |r j|)^2 ≤ (m:ℝ)*∑ j, (r j)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun j => |r j|)
  simpa [nsmul_eq_mul,sq_abs] using h

set_option maxHeartbeats 2000000 in
theorem root_inverse_radial12 (y : ℂ) (r : ℝ)
    (hy : 1/2 ≤ ‖y‖) (hy' : ‖y‖ ≤ 2) (hr : 0 ≤ r) (hr' : r ≤ 2) :
    ‖y-((r^2:ℝ):ℂ)*star y⁻¹‖ ≤ 8*|‖y‖-r| := by
  have hp : 0 < ‖y‖ := by linarith
  have hn : ‖y‖ ≠ 0 := hp.ne'
  have he : y-((r^2:ℝ):ℂ)*star y⁻¹ = (((1-r^2/‖y‖^2:ℝ):ℂ))*y := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq]
    simp only [star_mul,star_star,Complex.star_def,Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) ((starRingEnd ℂ) y) = y from by simp]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hf : |1-r^2/‖y‖^2| * ‖y‖ = |‖y‖-r| * ((‖y‖+r)/‖y‖) := by
    have hfac : 1-r^2/‖y‖^2 = (‖y‖-r)*(‖y‖+r)/‖y‖^2 := by field_simp [hn] <;> ring
    rw [hfac,abs_div,abs_mul,abs_of_nonneg (by linarith : 0 ≤ ‖y‖+r),abs_of_nonneg (sq_nonneg ‖y‖)]
    field_simp [hn] <;> ring
  rw [hf]
  apply (mul_le_mul_of_nonneg_left _ (abs_nonneg (‖y‖-r))).trans_eq (mul_comm _ _)
  exact (div_le_iff₀ hp).2 (by linarith)

theorem root_imag_inverse12 {m : ℕ} (y : Fin m → ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hy : ∀ j, 1/2 ≤ ‖y j‖) (hy' : ∀ j, ‖y j‖ ≤ 2) :
    |(∑ j, y j).im + r^2*(∑ j, (y j)⁻¹).im| ≤
      8*∑ j, |‖y j‖-r| := by
  have hpoint (j : Fin m) : |(y j).im+r^2*((y j)⁻¹).im| ≤ 8*|‖y j‖-r| := by
    have h := root_inverse_radial12 (y j) r (hy j) (hy' j) hr hr'
    have hi := Complex.abs_im_le_norm (y j-((r^2:ℝ):ℂ)*star (y j)⁻¹)
    have he : (y j-((r^2:ℝ):ℂ)*star (y j)⁻¹).im = (y j).im+r^2*((y j)⁻¹).im := by
      rw [Complex.sub_im,Complex.mul_im,Complex.star_def,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      ring
    rw [he] at hi
    exact hi.trans h
  rw [Complex.im_sum,Complex.im_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j, |(y j).im+r^2*((y j)⁻¹).im| := by simpa only [Real.norm_eq_abs] using
      (norm_sum_le Finset.univ (fun j => (y j).im+r^2*((y j)⁻¹).im))
    _ ≤ ∑ j, 8*|‖y j‖-r| := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = _ := by rw [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
theorem centroid_imag_bound12 {m : ℕ} (hm : 0 < m) (a : ℝ) (y w : Fin m → ℂ)
    (r : ℝ) (ha : 0 < a) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hy : ∀ j, 1/2 ≤ ‖y j‖) (hy' : ∀ j, ‖y j‖ ≤ 2)
    (hf : CriticalFactorization (a:ℂ) y w)
    (hf0 : 1 ≤ ‖(targetPolynomial (a:ℂ) y).eval 0‖) :
    (((a:ℂ)+∑ j, y j)/((m:ℂ)+1)).im^2 ≤
      4608*rootLogLoss12 (fun j => ‖y j‖) r/(m:ℝ)+
      32*((∑ j, ‖w j‖^2)/(m:ℝ))^m := by
  let M : ℝ := m
  let N : ℝ := M+1
  let D := rootLogLoss12 (fun j => ‖y j‖) r
  let L := ∑ j, |‖y j‖-r|
  let R := ∏ j, ‖w j‖
  let B := (∑ j, ‖w j‖^2)/M
  let E : ℂ := ((a:ℂ)+∑ j, y j)/((m:ℂ)+1)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 ≤ R := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hy0 (j : Fin m) : 0 < ‖y j‖ := by linarith [hy j]
  have hD : 0 ≤ D := rootLogLoss_nonneg12 _ _ hy0 (by linarith)
  have hne (j : Fin m) : y j ≠ 0 := norm_pos_iff.mp (hy0 j)
  have hL2 : L^2 ≤ 36*M*D := by
    have hsq := sum_abs_sq12 (fun j => ‖y j‖-r)
    have hbound := root_radial_square_sum12 (fun j => ‖y j‖) r (by linarith) hy0
      (fun j => (div_le_iff₀ (show 0 < r by linarith)).2 (by linarith [hy' j]))
    have hr2 : r^2 ≤ 4 := by nlinarith only [mul_nonneg (show 0 ≤ 2-r by linarith) (show 0 ≤ 2+r by linarith)]
    have hb : 9*r^2*D ≤ 36*D := by nlinarith only [mul_le_mul_of_nonneg_right hr2 hD]
    change (∑ j, (‖y j‖-r)^2) ≤ 9*r^2*D at hbound
    exact hsq.trans (by have hh := mul_le_mul_of_nonneg_left (hbound.trans hb) hM.le; change _ ≤ 36*M*D; linarith only [hh])
  have hderiv := logarithmic_derivative_roots12 (a:ℂ) y (Complex.ofReal_ne_zero.mpr ha.ne') hne
  let f := targetPolynomial (a:ℂ) y
  let Z : ℂ := f.derivative.eval 0/f.eval 0
  have hlog : (∑ j, (y j)⁻¹).im = -Z.im := by
    have h := congrArg Complex.im hderiv
    simpa [Z,f,Complex.sub_im,neg_div,Complex.neg_im,Complex.inv_im] using h
  have hZn : ‖Z‖ ≤ N*R := by
    unfold Z f
    have hd : ‖(m:ℂ)+1‖ = N := by dsimp [N,M]; simpa using degree_norm m (1:ℂ)
    rw [norm_div,derivative_eval_product9 (a:ℂ) y w hf,norm_mul,hd,norm_prod]
    simp only [Complex.ofReal_zero,zero_sub,norm_neg]
    have hpos : 0 < ‖(targetPolynomial (a:ℂ) y).eval 0‖ := by linarith
    apply (div_le_iff₀ hpos).2
    change N*R ≤ N*R*‖(targetPolynomial (a:ℂ) y).eval 0‖
    simpa using mul_le_mul_of_nonneg_left hf0 (mul_nonneg hN.le hR)
  have hroot := root_imag_inverse12 y r (by linarith) hr' hy hy'
  rw [hlog] at hroot
  have hIm : |(∑ j, y j).im| ≤ 8*L+4*(N*R) := by
    have h := abs_add_le ((∑ j, y j).im-r^2*Z.im) (r^2*Z.im)
    have he : (∑ j, y j).im-r^2*Z.im+r^2*Z.im=(∑ j, y j).im := by ring
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg r)] at h
    have hr2 : r^2 ≤ 4 := by nlinarith only [mul_nonneg (show 0 ≤ 2-r by linarith) (show 0 ≤ 2+r by linarith)]
    have hZim := (Complex.abs_im_le_norm Z).trans hZn
    have hh := mul_le_mul hr2 hZim (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    change |(∑ j, y j).im + r^2 * -Z.im| ≤ 8*L at hroot
    rw [show (∑ j, y j).im+r^2*(-Z.im)=(∑ j, y j).im-r^2*Z.im by ring] at hroot
    linarith only [h,hroot,hh]
  have hEim : |E.im| ≤ 8*L/N+4*R := by
    dsimp [E]
    have hcast : (m:ℂ)+1=(N:ℂ) := by dsimp [N,M]; push_cast; ring
    rw [hcast,Complex.div_ofReal_im,Complex.add_im,Complex.ofReal_im,zero_add,abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).2
    have he : (8*L/N+4*R)*N=8*L+4*(N*R) := by field_simp [hN.ne'] <;> ring
    rw [he]; exact hIm
  have hB : R^2 ≤ B^m := by
    have hh := amgm_fin_pow hm (fun j => ‖w j‖^2) (fun j => sq_nonneg ‖w j‖)
    change (∏ j, ‖w j‖^2) ≤ B^m at hh
    unfold R
    simpa only [Finset.prod_pow] using hh
  have hEN : E.im^2 ≤ (8*L/N+4*R)^2 := by
    rw [← sq_abs E.im]
    gcongr
  have hLdiv : L^2/N^2 ≤ 36*D/M := by
    have hN2 : M^2 ≤ N^2 := by dsimp [N]; nlinarith only [hM.le]
    calc
      _ ≤ (36*M*D)/N^2 := (div_le_div_iff_of_pos_right (sq_pos_of_pos hN)).2 hL2
      _ ≤ (36*M*D)/M^2 := by gcongr
      _ = _ := by field_simp [hM.ne'] <;> ring
  change E.im^2 ≤ 4608*D/M+32*B^m
  have hsq : (8*L/N+4*R)^2 ≤ 128*(L^2/N^2)+32*R^2 := by
    have hh := sq_nonneg (8*L/N-4*R)
    rw [← div_pow]
    ring_nf at hh ⊢
    linarith only [hh]
  calc
    E.im^2 ≤ (8*L/N+4*R)^2 := hEN
    _ ≤ 128*(L^2/N^2)+32*R^2 := hsq
    _ ≤ 128*(36*D/M)+32*B^m := add_le_add (mul_le_mul_of_nonneg_left hLdiv (by norm_num)) (mul_le_mul_of_nonneg_left hB (by norm_num))
    _ = _ := by ring

-- The reciprocal-to-centroid comparison and the derivative product give
-- exactly the v^2 estimate needed for the manuscript's absorption.
set_option maxHeartbeats 4000000 in
theorem scaled_imag_bound12 {m : ℕ} (hm : 0 < m) (a h r : ℝ)
    (y w q : Fin m → ℂ) (ha : 0 < a) (hh : 0 ≤ h) (hh' : h ≤ 2)
    (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hy : ∀ j, 1/2 ≤ ‖y j‖) (hy' : ∀ j, ‖y j‖ ≤ 2)
    (hq : ∀ j, 1/2 ≤ ‖q j‖) (hq' : ∀ j, ‖q j‖ ≤ 1)
    (he : ∀ j, (q j)⁻¹ = (h:ℂ)-w j)
    (hf : CriticalFactorization (a:ℂ) y w)
    (hf0 : 1 ≤ ‖(targetPolynomial (a:ℂ) y).eval 0‖) :
    (((h:ℂ)*(∑ j, q j)/(m:ℂ)).im)^2 ≤
      40000*(rootLogLoss12 (fun j => ‖y j‖) r/(m:ℝ)+
      (reciprocalLogLoss12 q)^2/(m:ℝ)^2+((∑ j, ‖w j‖^2)/(m:ℝ))^m) := by
  let M : ℝ := m
  let D := rootLogLoss12 (fun j => ‖y j‖) r
  let P := reciprocalLogLoss12 q
  let B := (∑ j, ‖w j‖^2)/M
  let E : ℂ := ((a:ℂ)+∑ j, y j)/((m:ℂ)+1)
  let v := ((h:ℂ)*(∑ j, q j)/(m:ℂ)).im
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm
  have hD : 0 ≤ D := rootLogLoss_nonneg12 _ _ (fun j => by linarith [hy j]) (by linarith)
  have hP : 0 ≤ P := by
    unfold P reciprocalLogLoss12
    apply Finset.sum_nonneg
    intro j _
    have hl := Real.log_le_sub_one_of_pos (show 0 < ‖q j‖ by linarith [hq j])
    linarith only [hl,hq' j]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE := centroid_imag_bound12 hm a y w r ha hr hr' hy hy' hf hf0
  change E.im^2 ≤ 4608*D/M+32*B^m at hE
  have hcent := critical_centroid8 hm (a:ℂ) y w hf
  change (∑ j, w j)/(M:ℂ)=E at hcent
  have him := congrArg Complex.im hcent
  rw [Complex.div_ofReal_im] at him
  have hd := reciprocal_imaginary_error12 h q w hq hq' he
  change |(∑ j, q j).im-(∑ j, w j).im| ≤ 3*P at hd
  have hQ : |(∑ j, q j).im/M| ≤ |E.im|+3*P/M := by
    have hi := abs_add_le ((∑ j, q j).im-(∑ j, w j).im) ((∑ j, w j).im)
    rw [sub_add_cancel] at hi
    have h := hi.trans (add_le_add_right hd _)
    rw [abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).2
    have heq := (div_eq_iff hM.ne').1 him
    have hW : |(∑ j, w j).im| = |E.im| * M := by
      calc
        _ = |E.im * M| := congrArg abs heq
        _ = _ := by rw [abs_mul, abs_of_pos hM]
    rw [hW] at h
    have heq' : (|E.im|+3*P/M)*M=3*P+|E.im| * M := by field_simp [hM.ne'] <;> ring
    rw [heq']; exact h
  have hv : v=h*((∑ j, q j).im/M) := by
    dsimp [v,M]
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
    simp [Complex.mul_im] <;> ring
  have habsv : |v| ≤ 2*(|E.im|+3*P/M) := by
    rw [hv,abs_mul,abs_of_nonneg hh]
    exact mul_le_mul hh' hQ (abs_nonneg _) (by norm_num)
  have hsq : v^2 ≤ 8*E.im^2+72*P^2/M^2 := by
    have hh : v^2 ≤ (2*(|E.im|+3*P/M))^2 := by
      rw [← sq_abs v]
      gcongr
    have hyoung := sq_nonneg (|E.im|-3*P/M)
    have he : (3*P/M)^2=9*P^2/M^2 := by rw [div_pow,mul_pow]; norm_num
    have he' : |E.im|^2=E.im^2 := sq_abs _
    have hmid : (2*(|E.im|+3*P/M))^2 ≤ 8*|E.im|^2+8*(3*P/M)^2 := by
      ring_nf at hyoung ⊢
      linarith only [hyoung]
    calc
      v^2 ≤ (2*(|E.im|+3*P/M))^2 := hh
      _ ≤ 8*|E.im|^2+8*(3*P/M)^2 := hmid
      _ = _ := by rw [he,he']; ring
  change v^2 ≤ 40000*(D/M+P^2/M^2+B^m)
  calc
    v^2 ≤ 8*E.im^2+72*P^2/M^2 := hsq
    _ ≤ 8*(4608*D/M+32*B^m)+72*P^2/M^2 := add_le_add_right (mul_le_mul_of_nonneg_left hE (by norm_num)) _
    _ = 36864*(D/M)+256*B^m+72*(P^2/M^2) := by ring
    _ ≤ 40000*(D/M+P^2/M^2+B^m) := by
      linarith only [div_nonneg hD hM.le,div_nonneg (sq_nonneg P) (sq_nonneg M),pow_nonneg hB m]

-- Bound the critical square moment in terms of the real and imaginary
-- displacement of lambda and the centered variance.
set_option maxHeartbeats 2000000 in
theorem critical_second_from_centered12 {m : ℕ} (hm : 0 < m) (h : ℝ)
    (q w : Fin m → ℂ) (lam : ℂ)
    (hq : ∀ j, 1/2 ≤ ‖q j‖)
    (he : ∀ j, (q j)⁻¹=(h:ℂ)-w j)
    (hmean : ∑ j, ((h:ℂ)*q j-lam)=0) :
    (∑ j, ‖w j‖^2)/(m:ℝ) ≤
      4*(‖lam-1‖^2+(∑ j, ‖(h:ℂ)*q j-lam‖^2)/(m:ℝ)) := by
  let M : ℝ := m
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm
  have hpoint (j : Fin m) : ‖w j‖^2 ≤ 4*‖(h:ℂ)*q j-1‖^2 := by
    have hne : q j ≠ 0 := norm_pos_iff.mp (by linarith [hq j])
    have hmul : (h:ℂ)*q j-1=w j*q j := by
      have hh := congrArg (fun z : ℂ => z*q j) (he j)
      simp only [inv_mul_cancel₀ hne,sub_mul] at hh
      linear_combination -hh
    rw [hmul,norm_mul,mul_pow]
    have hq2 : 1/4 ≤ ‖q j‖^2 := by nlinarith only [mul_nonneg (show 0 ≤ ‖q j‖-1/2 by linarith [hq j]) (show 0 ≤ ‖q j‖+1/2 by positivity)]
    have hh := mul_le_mul_of_nonneg_left hq2 (sq_nonneg ‖w j‖)
    linarith only [hh]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum] at hsum
  have hshift := centered_norm_shift12 (fun j => (h:ℂ)*q j-lam) (lam-1) hmean
  have hpoint' (j : Fin m) : (h:ℂ)*q j-lam+(lam-1)=(h:ℂ)*q j-1 := by ring
  simp_rw [hpoint'] at hshift
  rw [hshift] at hsum
  apply (div_le_iff₀ hM).2
  have heq : (4*(‖lam-1‖^2+(∑ j, ‖(h:ℂ)*q j-lam‖^2)/M))*M =
      4*((∑ j, ‖(h:ℂ)*q j-lam‖^2)+M*‖lam-1‖^2) := by field_simp [hM.ne'] <;> ring
  rw [heq]
  exact hsum

/-! The final absorption implication in the manuscript.  This is a finite
algebraic lemma, NOT a proof that the hypotheses hold along every bounded
positive-scale counterexample sequence. -/
theorem stability_finite_contradiction12
    (D P T V I B M K L c C p e ε : ℝ)
    (hD : 0 ≤ D) (hP : 0 < P) (hP1 : P ≤ 1)
    (hT : 0 ≤ T) (hV : 0 ≤ V) (hI : 0 ≤ I) (hB : 0 ≤ B)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (he : 0 ≤ e) (heps : 0 ≤ ε)
    (hA : D+P+c*T+c*(V/M) ≤ C*I+p*P)
    (hIbound : I ≤ K*(D/M+P^2/M^2+e*B))
    (hBbound : B ≤ L*(T+I+V))
    (hsmall0 : K*e*L ≤ 1/2)
    (hsmall1 : 2*K/M ≤ ε)
    (hsmall2 : 2*K*e*L*M ≤ ε)
    (hsmall3 : C*ε ≤ c/2) (hsmall4 : C*ε+p ≤ 1/2) : False := by
  have hm : 0 < M := by linarith
  have hW : 0 ≤ V/M := div_nonneg hV hm.le
  have hPM : P^2/M^2 ≤ P/M := by
    rw [← div_pow]
    have hp0 : 0 ≤ P/M := div_nonneg hP.le hm.le
    have hp1 : P/M ≤ 1 := (div_le_iff₀ hm).2 (by linarith)
    nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have hI' : I ≤ (K/M)*(D+P)+(K*e)*B := by
    have hh := mul_le_mul_of_nonneg_left hPM hK
    have heq : K*(D/M+P/M+e*B) = (K/M)*(D+P)+(K*e)*B := by ring
    nlinarith only [hIbound,hh,heq]
  have h1 := mul_le_mul_of_nonneg_left hBbound (mul_nonneg hK he)
  have h2 := mul_le_mul_of_nonneg_right hsmall0 hI
  have hI'' : I ≤ (2*K/M)*(D+P)+(2*K*e*L)*(T+V) := by
    have h1' : K*e*B ≤ K*e*L*(T+I+V) := by convert h1 using 1 <;> ring
    ring_nf at hI' h1' h2 ⊢
    linarith only [hI',h1',h2]
  have h3 := mul_le_mul_of_nonneg_right hsmall1 (add_nonneg hD hP.le)
  have h4 : 2*K*e*L ≤ ε := by
    have hh := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*K*e*L by positivity)
    linarith only [hh,hsmall2]
  have h5 := mul_le_mul_of_nonneg_right h4 hT
  have h6 := mul_le_mul_of_nonneg_right hsmall2 hW
  have hVM : M*(V/M) = V := by field_simp [hm.ne']
  have hI''' : I ≤ ε*(D+P+T+V/M) := by
    nlinarith only [hI'',h3,h5,h6,hVM,
      show (2*K*e*L*M)*(V/M) = (2*K*e*L)*V by rw [mul_assoc, hVM]]
  exact stability_absorption12 D P T (V/M) I c C ε p hD hP hT hW hc hC heps hp
    hA hI''' hsmall3 hsmall4

/-! Relative logarithmic correction (the manuscript's equation large-second-log).
The quadratic coefficient is computed from an elementary primitive rather than
from a separate theorem about holomorphic convergence. -/

def centeredSecondIntegral12 (m : ℕ) (l : ℂ) : ℂ :=
  ∫ t in (-1/(m:ℝ))..1, (t:ℂ)^2*(1-(t:ℂ)*l)^(m-2)

def centeredSecondRatio12 (m : ℕ) (l : ℂ) : ℂ :=
  (m:ℂ)^3*centeredSecondIntegral12 m l / centeredIntegral12 m l

def centeredSecondPrimitive12 (p : ℕ) (l a : ℂ) : ℂ :=
  -(a^(p+1)/((p:ℂ)+1)-2*a^(p+2)/((p:ℂ)+2)+a^(p+3)/((p:ℂ)+3))/l^3

set_option maxHeartbeats 2000000 in
theorem centered_second_primitive_deriv12 (p : ℕ) (l : ℂ) (hl : l ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => centeredSecondPrimitive12 p l (1-(u:ℂ)*l))
      ((t:ℂ)^2*(1-(t:ℂ)*l)^p) t := by
  have hp1 : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (show p+1 ≠ 0 by omega)
  have hp2 : (p:ℂ)+2 ≠ 0 := by exact_mod_cast (show p+2 ≠ 0 by omega)
  have hp3 : (p:ℂ)+3 ≠ 0 := by exact_mod_cast (show p+3 ≠ 0 by omega)
  have hd : HasDerivAt (fun z : ℂ => 1-z*l) (-l) (t:ℂ) := by
    simpa using ((hasDerivAt_id' (t:ℂ)).mul_const l).const_sub (1:ℂ)
  have h1 := (hd.pow (p+1)).div_const ((p:ℂ)+1)
  have h2 := ((hd.pow (p+2)).const_mul 2).div_const ((p:ℂ)+2)
  have h3 := (hd.pow (p+3)).div_const ((p:ℂ)+3)
  have h := ((((h1.sub h2).add h3).neg).div_const (l^3)).comp_ofReal
  convert h using 1 <;> try rfl
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show p+1-1=p by omega, show p+2-1=p+1 by omega,
    show p+3-1=p+2 by omega]
  rw [pow_succ (1-(t:ℂ)*l) (p+1), pow_succ (1-(t:ℂ)*l) p]
  field_simp [hp1,hp2,hp3,hl] <;> ring

theorem centered_second_formula12 (p : ℕ) (l : ℂ) (hl : l ≠ 0) :
    centeredSecondIntegral12 (p+2) l =
      centeredSecondPrimitive12 p l (1-l) -
      centeredSecondPrimitive12 p l (1+l/((p:ℂ)+2)) := by
  have hc : Continuous (fun t : ℝ => (t:ℂ)^2*(1-(t:ℂ)*l)^p) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1/((p+2:ℕ):ℝ)) (b := 1)
    (fun t _ => centered_second_primitive_deriv12 p l hl t) (hc.intervalIntegrable _ _)
  unfold centeredSecondIntegral12
  rw [Nat.add_sub_cancel, hi]
  push_cast
  simp only [one_mul]
  congr 2 <;> ring

-- The factored finite formula avoids cancellation between terms of size m².
set_option maxHeartbeats 4000000 in
theorem centered_second_ratio_formula12 {m : ℕ} (hm : 2 ≤ m) (l : ℂ)
    (hl : l ≠ 0) (ha : 1+l/(m:ℂ) ≠ 0)
    (hC : centeredIntegral12 m l ≠ 0) :
    let g : ℂ := (m:ℂ)⁻¹
    let a : ℂ := 1+l*g
    let b : ℂ := 1-l
    let E : ℂ := (b/a)^(m-1)
    let E2 : ℂ := (m:ℂ)^2*E
    centeredSecondRatio12 m l =
      (2/(1-g^2)+(l^2-2*l)/(1+g) -
        E2*(2*g^2/(1-g^2)+(l^2+2*l*g)/(1+g))) /
      (l^2/(1+g)*(a^2-E*b^2)) := by
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, m = p+2 := ⟨m-2,by omega⟩
  dsimp only
  let M : ℂ := (p:ℂ)+2
  let a : ℂ := 1+l/M
  let b : ℂ := 1-l
  let E : ℂ := (b/a)^(p+1)
  have hmC : ((p+2:ℕ):ℂ) = M := by simp [M]
  have hM : M ≠ 0 := by dsimp [M]; exact_mod_cast (show p+2 ≠ 0 by omega)
  have hM1 : M-1 ≠ 0 := by
    have he : M-1 = ((p+1:ℕ):ℂ) := by push_cast; dsimp [M]; ring
    rw [he]; exact_mod_cast (show p+1 ≠ 0 by omega)
  have hM2 : M+1 ≠ 0 := by
    have he : M+1 = ((p+3:ℕ):ℂ) := by push_cast; dsimp [M]; ring
    rw [he]; exact_mod_cast (show p+3 ≠ 0 by omega)
  have ha' : a ≠ 0 := by simpa [a,hmC] using ha
  have hpow : b^(p+1) = a^(p+1)*E := by
    unfold E
    rw [div_pow]
    field_simp [pow_ne_zero _ ha']
  have hpow' : b^(p+2) = a^(p+1)*E*b := by
    rw [show p+2=(p+1)+1 by omega,pow_succ,hpow]
  have hpow'' : b^(p+3) = a^(p+1)*E*b^2 := by
    rw [show p+3=(p+2)+1 by omega,pow_succ,hpow']; ring
  have ha2 : a^(p+2)=a^(p+1)*a := by rw [show p+2=(p+1)+1 by omega,pow_succ]
  have ha3 : a^(p+3)=a^(p+1)*a^2 := by rw [show p+3=(p+2)+1 by omega,pow_succ,ha2]; ring
  have hCI : centeredIntegral12 (p+2) l = M/((M+1)*l)*a^(p+1)*(a^2-E*b^2) := by
    rw [centered_integral_formula12 _ l hl,hmC]
    change M/((M+1)*l)*(a^(p+3)-b^(p+3)) = _
    rw [ha3,hpow'']; ring
  have hN : a^2-E*b^2 ≠ 0 := by
    intro h; rw [hCI,h,mul_zero] at hC; exact hC rfl
  have hplus : 1+M⁻¹ ≠ 0 := by
    intro h; apply hM2; have hh := congrArg (fun z : ℂ => M*z) h
    simpa [mul_add,hM] using hh
  have hsquare : 1-M⁻¹^2 ≠ 0 := by
    intro h
    have hh := congrArg (fun z : ℂ => M^2*z) h
    have he : M^2*(1-M⁻¹^2)=(M-1)*(M+1) := by field_simp [hM] <;> ring
    change M^2*(1-M⁻¹^2)=M^2*0 at hh
    rw [he,mul_zero] at hh
    exact (mul_ne_zero hM1 hM2) hh
  have hp1 : (p:ℂ)+1 = M-1 := by dsimp [M]; ring
  have hp3 : (p:ℂ)+3 = M+1 := by dsimp [M]; ring
  have hI : centeredSecondIntegral12 (p+2) l =
      a^(p+1)/l^3*((1/(M-1)-2*a/M+a^2/(M+1))-
        E*(1/(M-1)-2*b/M+b^2/(M+1))) := by
    rw [centered_second_formula12 p l hl]
    change centeredSecondPrimitive12 p l b - centeredSecondPrimitive12 p l a = _
    unfold centeredSecondPrimitive12
    rw [hpow,hpow',hpow'',ha2,ha3,hp1,hp3]
    change -(a^(p+1)*E/(M-1)-2*(a^(p+1)*E*b)/M+(a^(p+1)*E*b^2)/(M+1))/l^3-
      -(a^(p+1)/(M-1)-2*(a^(p+1)*a)/M+a^(p+1)*a^2/(M+1))/l^3 = _
    ring
  unfold centeredSecondRatio12
  rw [hmC,hI,hCI]
  simp only [show p+2-1=p+1 by omega, ← div_eq_mul_inv]
  change M^3*(a^(p+1)/l^3*((1/(M-1)-2*a/M+a^2/(M+1))-
      E*(1/(M-1)-2*b/M+b^2/(M+1)))) /
      (M/((M+1)*l)*a^(p+1)*(a^2-E*b^2)) =
      (2/(1-M⁻¹^2)+(l^2-2*l)/(1+M⁻¹)-
        (M^2*E)*(2*M⁻¹^2/(1-M⁻¹^2)+(l^2+2*l*M⁻¹)/(1+M⁻¹))) /
      (l^2/(1+M⁻¹)*(a^2-E*b^2))
  have heA : M^3*(1/(M-1)-2*a/M+a^2/(M+1)) =
      2/(1-M⁻¹^2)+(l^2-2*l)/(1+M⁻¹) := by
    have hden : M^2-1 ≠ 0 := by
      rw [show M^2-1=(M-1)*(M+1) by ring]
      exact mul_ne_zero hM1 hM2
    dsimp [a]
    field_simp [hM,hM1,hM2,hplus,hsquare,hden] <;> ring <;>
      field_simp [hden,show -1+M^2 ≠ 0 by simpa [sub_eq_add_neg,add_comm] using hden] <;> ring
  have heB : M*(1/(M-1)-2*b/M+b^2/(M+1)) =
      2*M⁻¹^2/(1-M⁻¹^2)+(l^2+2*l*M⁻¹)/(1+M⁻¹) := by
    have hden : M^2-1 ≠ 0 := by
      rw [show M^2-1=(M-1)*(M+1) by ring]
      exact mul_ne_zero hM1 hM2
    dsimp [b]
    field_simp [hM,hM1,hM2,hplus,hsquare,hden] <;> ring <;>
      field_simp [hden,show -1+M^2 ≠ 0 by simpa [sub_eq_add_neg,add_comm] using hden] <;> ring
  rw [← heA,← heB]
  field_simp [hM,hM1,hM2,hl,ha',pow_ne_zero _ ha',hN,hplus] <;> ring

-- Small perturbations of a nonzero centered integral, with an error proportional
-- to S even if S is arbitrarily small.
theorem log_norm_linear_error12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    |Real.log ‖1+z‖-z.re| ≤ 2*‖z‖^2 := by
  have h := log_norm_quadratic12 z hz
  have hsq := Complex.abs_re_le_norm (z^2)
  rw [norm_pow] at hsq
  have htri : |Real.log ‖1+z‖-z.re| ≤ |Real.log ‖1+z‖-z.re+(z^2).re/2|+|(z^2).re/2| := by
    have hh := abs_add_le (Real.log ‖1+z‖-z.re+(z^2).re/2) (-((z^2).re/2))
    rw [show Real.log ‖1+z‖-z.re+(z^2).re/2 + -((z^2).re/2) = Real.log ‖1+z‖-z.re by ring,abs_neg] at hh
    exact hh
  rw [abs_div,show |(2:ℝ)|=2 by norm_num] at htri
  have hcube := mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)
  linarith only [h,htri,hsq,hcube,sq_nonneg ‖z‖]

-- A finite logarithmic correction estimate expressed using S = m V.
-- The hypotheses are the integrated remainder and the finite coefficient bound;
-- the coefficient itself is computed by centered_second_ratio_formula12.
set_option maxHeartbeats 2000000 in
theorem relative_log_correction12 (J C B L : ℂ) (M S K : ℝ)
    (hM : 256 ≤ M) (hS : 0 ≤ S) (hSM : S ≤ M) (hB : ‖B‖ ≤ S)
    (hC : 1/2 ≤ ‖C‖) (hK : 0 ≤ K) (hKM : 128*K ≤ M)
    (hL : ‖L-1‖ ≤ 1/32)
    (hR : ‖J-C+B*L*C/((2:ℂ)*(M:ℂ)^2)‖ ≤ K*S/M^3) :
    J ≠ 0 ∧ -B.re/(2*M^2)-S/(16*M^2) ≤ Real.log (‖J‖/‖C‖) := by
  let e : ℂ := J/C-1
  let a : ℂ := B/((2:ℂ)*(M:ℂ)^2)
  let f : ℂ := e+a*L
  let d : ℝ := S/M^2
  have hMp : 0 < M := by linarith
  have hMC : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMp.ne'
  have hCn : C ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdM : d ≤ 1/M := by
    dsimp [d]
    apply (div_le_iff₀ (sq_pos_of_pos hMp)).2
    have he : 1/M*M^2=M := by field_simp [hMp.ne'] <;> ring
    rwa [he]
  have hdsmall : d ≤ 1/256 := hdM.trans ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hMp (by norm_num : (0:ℝ)<256)).2 hM)
  have ha : ‖a‖ ≤ d/2 := by
    dsimp [a,d]
    rw [norm_div,norm_mul,norm_pow,Complex.norm_of_nonneg hMp.le,show ‖(2:ℂ)‖=2 by norm_num]
    calc
      _ ≤ S/(2*M^2) := div_le_div_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  have hf : ‖f‖ ≤ d/64 := by
    have he : f = (J-C+B*L*C/((2:ℂ)*(M:ℂ)^2))/C := by
      dsimp [f,e,a]; field_simp [hMC,hCn] <;> ring
    rw [he,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hCn)).2
    have h1 : K*S/M^3 ≤ d/128 := by
      dsimp [d]
      apply (div_le_iff₀ (pow_pos hMp 3)).2
      have heq : S/M^2/128*M^3 = M*S/128 := by field_simp [hMp.ne'] <;> ring
      rw [heq]
      nlinarith only [mul_le_mul_of_nonneg_right hKM hS]
    nlinarith only [hR,h1,mul_le_mul_of_nonneg_right hC (show 0 ≤ d/64 by positivity)]
  have hL' : ‖L‖ ≤ 2 := by
    have hh := norm_add_le (L-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    linarith
  have he : ‖e‖ ≤ 2*d := by
    have hh := norm_sub_le f (a*L)
    rw [show f-a*L=e by dsimp [f]; ring,norm_mul] at hh
    nlinarith only [hh,hf,mul_le_mul ha hL' (norm_nonneg L) (by positivity : 0 ≤ d/2),hd]
  have hes : ‖e‖ ≤ 1/2 := by linarith
  have hen : 1+e ≠ 0 := one_add_ne_zero_small12 e hes
  have hJe : 1+e=J/C := by dsimp [e]; ring
  have hJ : J ≠ 0 := by intro h; apply hen; rw [hJe,h,zero_div]
  have hdiff : ‖e+a‖ ≤ d/32 := by
    have hh := norm_sub_le f (a*(L-1))
    rw [show f-a*(L-1)=e+a by dsimp [f]; ring,norm_mul] at hh
    have hp := mul_le_mul ha hL (norm_nonneg _) (by positivity : 0 ≤ d/2)
    linarith only [hh,hp,hf]
  have hre : -(e+a).re ≤ ‖e+a‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have haRe : a.re = B.re/(2*M^2) := by
    dsimp [a]
    rw [show (2:ℂ)*(M:ℂ)^2=((2*M^2:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re]
  have hlog := (abs_le.mp (log_norm_linear_error12 e hes)).1
  rw [hJe,norm_div] at hlog
  have hsq : 2*‖e‖^2 ≤ d/32 := by
    have h1 := mul_le_mul he he (norm_nonneg e) (by positivity : 0 ≤ 2*d)
    have h2 := mul_le_mul_of_nonneg_right hdsmall hd
    nlinarith only [h1,h2]
  rw [Complex.add_re,haRe] at hre
  refine ⟨hJ, ?_⟩
  have hre' : -(e.re+B.re/(2*M^2)) ≤ d/32 := hre.trans hdiff
  have hlog' : e.re - 2*‖e‖^2 ≤ Real.log (‖J‖/‖C‖) := by linarith only [hlog]
  calc
    _ = -B.re/(2*M^2)-d/16 := by dsimp [d]; ring
    _ ≤ e.re-2*‖e‖^2 := by
      rw [neg_div]
      linarith only [hre',hsq]
    _ ≤ _ := hlog' 

theorem centeredC_lower12 {m : ℕ} (hm : 2 ≤ m) (l : ℂ) (hl : ‖l-1‖ ≤ 1/240) :
    1/2 ≤ ‖centeredIntegral12 m l‖ := by
  let z := l-1
  let r : ℝ := 1+1/(m:ℝ)
  let p : ℂ := 1+z/((m:ℂ)+1)
  let w : ℂ := -z/((r:ℂ)*p)
  have hmR : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hr : 1 ≤ r := by dsimp [r]; have := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ (m:ℝ) by linarith); linarith
  have hz : ‖z‖ ≤ 1/240 := hl
  have hp1 : ‖z/((m:ℂ)+1)‖ ≤ 1/4 := by
    rw [norm_div]
    have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using degree_norm m (1:ℂ)
    rw [hn]
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).2 (by linarith)
  have hp : 1/2 ≤ ‖p‖ := by
    have hh := norm_sub_le p (z/((m:ℂ)+1))
    rw [show p-z/((m:ℂ)+1)=1 by dsimp [p]; ring,norm_one] at hh
    linarith
  have hpn : p ≠ 0 := norm_pos_iff.mp (by linarith)
  have hwn : ‖w‖ ≤ 1/2 := by
    dsimp [w]
    rw [norm_div,norm_neg,norm_mul,Complex.norm_of_nonneg (show 0 ≤ r by linarith)]
    have hh := mul_le_mul_of_nonneg_right hr (norm_nonneg p)
    apply (div_le_iff₀ (by positivity : 0 < r*‖p‖)).2
    nlinarith only [hh,hp,hz]
  have hw2 : ‖w^(m+1)‖ ≤ 1/2 := by
    rw [norm_pow]
    calc
      _ ≤ ‖w‖^1 := by
        have h : ‖w‖ ≤ 1 := by linarith
        have he : 1 ≤ m+1 := by omega
        exact real_pow_antitone12 ‖w‖ (norm_nonneg _) h he
      _ ≤ _ := by simpa using hwn
  have hwn' : 1-w^(m+1) ≠ 0 := by simpa [sub_eq_add_neg] using one_add_ne_zero_small12 (-(w^(m+1))) (by simpa using hw2)
  have hln : l ≠ 0 := by
    have hh := norm_add_le ((1:ℂ)-l) l
    rw [sub_add_cancel,norm_one,norm_sub_rev (1:ℂ) l] at hh
    exact norm_pos_iff.mp (by linarith)
  have hlz : 1+z=l := by dsimp [z]; ring
  have hfac := centered_normalized_factor12 hm z (by linarith)
  change centeredIntegral12 m (1+z)=(r:ℂ)^m*p^(m+1)*(1-w^(m+1))/(1+z) at hfac
  rw [hlz] at hfac
  have hC : centeredIntegral12 m l ≠ 0 := by
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith))) (pow_ne_zero _ hpn)) hwn') hln
  have hR : 1 ≤ r^m := one_le_pow₀ hr
  have hRp : 0 < r^m := by linarith
  have hpos := norm_pos_iff.mpr hC
  have hlog := centered_log_lower12 hm z hz
  rw [hlz] at hlog
  change (1/4:ℝ)*z.re^2-z.im^2 ≤ Real.log (‖centeredIntegral12 m l‖/r^m) at hlog
  have him := Complex.abs_im_le_norm z
  have him2 : z.im^2 ≤ (1/240:ℝ)^2 := by
    rw [← sq_abs z.im]
    gcongr
    exact him.trans hz
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hpos hRp)
  have hratio : 1/2 ≤ ‖centeredIntegral12 m l‖/r^m := by
    nlinarith only [hlog,hlog',him2,sq_nonneg z.re]
  have hh := (le_div_iff₀ hRp).mp hratio
  linarith

set_option maxHeartbeats 4000000 in
theorem centered_second_ratio_limit12 (m : ℕ → ℕ) (l : ℕ → ℂ)
    (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop (𝓝 1)) :
    Tendsto (fun n => centeredSecondRatio12 (m n) (l n)) atTop (𝓝 1) := by
  let g : ℕ → ℂ := fun n => (m n:ℂ)⁻¹
  let a : ℕ → ℂ := fun n => 1+l n*g n
  let b : ℕ → ℂ := fun n => 1-l n
  let E : ℕ → ℂ := fun n => (b n/a n)^(m n-1)
  let E2 : ℕ → ℂ := fun n => (m n:ℂ)^2*E n
  have hmR : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hgR := tendsto_inv_atTop_zero.comp hmR
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g,Function.comp_def,Complex.ofReal_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp hgR
  have ha : Tendsto a atTop (𝓝 1) := by simpa [a] using (tendsto_const_nhds (x := (1:ℂ))).add (hl.mul hg)
  have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using (tendsto_const_nhds (x := (1:ℂ))).sub hl
  have hm2 := hm.eventually (eventually_ge_atTop 2)
  have hlclose : ∀ᶠ n in atTop, ‖l n-1‖ ≤ 1/240 := by
    have hh : Tendsto (fun n => ‖l n-1‖) atTop (𝓝 0) := by simpa using (hl.sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    exact (hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/240))).mono (fun _ h => h.le)
  have hdiv := hb.div ha (one_ne_zero : (1:ℂ) ≠ 0)
  have hd : Tendsto (fun n => ‖b n/a n‖) atTop (𝓝 0) := by simpa using hdiv.norm
  have hsmall : ∀ᶠ n in atTop, ‖b n/a n‖ ≤ 1/2 :=
    (hd.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h => h.le)
  have hp : ∀ᶠ n in atTop, ‖E n‖ ≤ 2*(1/2:ℝ)^(m n) := by
    filter_upwards [hm2,hsmall] with n hm' hn
    dsimp [E]; rw [norm_pow]
    calc
      _ ≤ (1/2:ℝ)^(m n-1) := pow_le_pow_left₀ (norm_nonneg _) hn _
      _ = _ := by
        have hpow : (1/2:ℝ)^(m n)=(1/2:ℝ)^(m n-1)*(1/2) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m n by omega),pow_succ]
        rw [hpow]; ring
  have hE : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' hp
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp hm)
  have hE2 : Tendsto E2 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => 2*((m n:ℝ)^2*(1/2:ℝ)^(m n))) atTop (𝓝 0) from ?_)
    · filter_upwards [hp] with n hn
      dsimp [E2]; rw [norm_mul,norm_pow,Complex.norm_natCast]
      nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (m n:ℝ))]
    · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp hm)
  have h1 : Tendsto (fun n => 1-g n^2) atTop (𝓝 (1:ℂ)) := by simpa using (tendsto_const_nhds (x := (1:ℂ))).sub (hg.pow 2)
  have h2 : Tendsto (fun n => 1+g n) atTop (𝓝 (1:ℂ)) := by simpa using (tendsto_const_nhds (x := (1:ℂ))).add hg
  have h3 : Tendsto (fun n => 2/(1-g n^2)+(l n^2-2*l n)/(1+g n)) atTop (𝓝 (1:ℂ)) := by
    have hh := ((tendsto_const_nhds (x := (2:ℂ))).div h1 one_ne_zero).add (((hl.pow 2).sub ((tendsto_const_nhds (x := (2:ℂ))).mul hl)).div h2 one_ne_zero)
    convert hh using 1 <;> norm_num
  have h4 : Tendsto (fun n => 2*g n^2/(1-g n^2)+(l n^2+2*l n*g n)/(1+g n)) atTop (𝓝 (1:ℂ)) := by
    have hh := (((tendsto_const_nhds (x := (2:ℂ))).mul (hg.pow 2)).div h1 one_ne_zero).add (((hl.pow 2).add (((tendsto_const_nhds (x := (2:ℂ))).mul hl).mul hg)).div h2 one_ne_zero)
    convert hh using 1 <;> norm_num
  have h5 : Tendsto (fun n => l n^2/(1+g n)*(a n^2-E n*b n^2)) atTop (𝓝 (1:ℂ)) := by
    have hh := ((hl.pow 2).div h2 one_ne_zero).mul ((ha.pow 2).sub (hE.mul (hb.pow 2)))
    convert hh using 1 <;> norm_num
  have h6 : Tendsto (fun n => (2/(1-g n^2)+(l n^2-2*l n)/(1+g n)-
      E2 n*(2*g n^2/(1-g n^2)+(l n^2+2*l n*g n)/(1+g n)))/
      (l n^2/(1+g n)*(a n^2-E n*b n^2))) atTop (𝓝 (1:ℂ)) := by
    simpa using (h3.sub (hE2.mul h4)).div h5 one_ne_zero
  have ha0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    have hna := ha.norm.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<‖(1:ℂ)‖))
    exact hna.mono (fun _ h => norm_pos_iff.mp h)
  have hl0 : ∀ᶠ n in atTop, l n ≠ 0 := by
    have hnl := hl.norm.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<‖(1:ℂ)‖))
    exact hnl.mono (fun _ h => norm_pos_iff.mp h)
  apply h6.congr'
  filter_upwards [hm2,hlclose,ha0,hl0] with n hn hz ha' hl'
  have hC := centeredC_lower12 hn (l n) hz
  have hCn : centeredIntegral12 (m n) (l n) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh := centered_second_ratio_formula12 hn (l n) hl' (by simpa [a,g,div_eq_mul_inv] using ha') hCn
  exact hh.symm

/-! Actual normalized counterexample data. All the structural fields follow
from BalancedNormalizedGC7 and malamud_pereira8C, not additional axioms. -/
structure Counterexample12 where
  m : ℕ
  mpos : 0 < m
  a : ℝ
  apos : 0 < a
  y : Fin m → ℂ
  w : Fin m → ℂ
  v : Fin m → ℂ
  budget : otherBudget y 0 = (m:ℝ)+1
  factor : CriticalFactorization (a:ℂ) y w
  weights : SchurWeights8 (allRoots8 (a:ℂ) y) w
  excluded : ∀ j, 1 < ‖(realCentre8 m a:ℂ)-w j‖
  direction : ∀ i, y i ≠ 0 → v i = unitDirection7 (y i)
  direction_norm : ∀ i, ‖v i‖ ≤ 1
  direction_sum : ‖∑ i, v i‖ ≤ 1

namespace Counterexample12

def h (d : Counterexample12) : ℝ := realCentre8 d.m d.a
def q (d : Counterexample12) : Fin d.m → ℂ := reciprocal8 d.h d.w
def k (d : Counterexample12) : ℝ := endpointK9 d.m d.h
def A (d : Counterexample12) : ℂ := arrayA10 d.q
def B (d : Counterexample12) : ℂ := arrayB10 d.q
def S (d : Counterexample12) : ℝ := arrayS10 d.q
def r (d : Counterexample12) : ℝ := 1+1/(d.m:ℝ)
def J (d : Counterexample12) (b : ℝ) : ℂ := (d.k:ℂ)*endpointJ9 d.h d.w b
def P (d : Counterexample12) : ℝ := reciprocalLogLoss12 d.q
def D (d : Counterexample12) : ℝ := rootLogLoss12 (fun i => ‖d.y i‖) d.r
def x (d : Counterexample12) : Fin d.m → ℂ := fun j => (d.h:ℂ)*d.q j
def lam (d : Counterexample12) : ℂ := (d.h:ℂ)*d.A/(d.m:ℂ)
def dev (d : Counterexample12) : Fin d.m → ℂ := fun j => d.x j-d.lam
def V (d : Counterexample12) : ℝ := arrayS10 d.dev/(d.m:ℝ)
def T (d : Counterexample12) : ℝ := (d.lam.re-1)^2
def I (d : Counterexample12) : ℝ := d.lam.im^2
def W (d : Counterexample12) : ℝ := (∑ j, ‖d.w j‖^2)/(d.m:ℝ)
def radial (d : Counterexample12) : ℝ := (∑ i, |‖d.y i‖-1|)/(d.m:ℝ)
def qloss (d : Counterexample12) : ℝ := reciprocalRadialLoss12 d.q/(d.m:ℝ)

theorem mRpos (d : Counterexample12) : 0 < (d.m:ℝ) := by exact_mod_cast d.mpos
theorem mCne (d : Counterexample12) : (d.m:ℂ) ≠ 0 := by exact_mod_cast d.mpos.ne'
theorem hpos (d : Counterexample12) : 0 < d.h := by
  unfold h realCentre8
  exact div_pos (mul_pos d.mRpos d.apos) (by positivity)
theorem kpos (d : Counterexample12) : 0 < d.k := by unfold k endpointK9; exact div_pos d.mRpos d.hpos
theorem qlt (d : Counterexample12) (j : Fin d.m) : ‖d.q j‖ < 1 := reciprocal_norm_lt_one8 _ _ d.excluded j
theorem qne (d : Counterexample12) (j : Fin d.m) : d.q j ≠ 0 := inv_ne_zero (excluded_difference_ne9 _ _ d.excluded j)
theorem qinv (d : Counterexample12) (j : Fin d.m) : (d.q j)⁻¹=(d.h:ℂ)-d.w j := by simp [q,reciprocal8]
theorem qlin (d : Counterexample12) (j : Fin d.m) : (d.h:ℂ)*d.q j=1+d.w j*d.q j := reciprocal_linear_identity8 _ _ d.excluded j
theorem wbudget (d : Counterexample12) : (∑ j, ‖d.w j‖) ≤ (d.m:ℝ)+d.h := normalized_critical_budget8 d.a d.y d.w d.apos.le d.budget d.weights
theorem are (d : Counterexample12) : -1 ≤ d.A.re := by
  unfold A arrayA10 q h
  exact reciprocal_sum_re_lower8 _ _ d.hpos d.excluded d.wbudget
-- If the direct reciprocal lower-bound interface changes, the normalized
-- version of the same theorem uses the actual factorization and weights.
theorem Sbound (d : Counterexample12) : d.S ≤ (d.m:ℝ) := by
  unfold S arrayS10
  calc
    _ ≤ ∑ _j : Fin d.m, (1:ℝ) := Finset.sum_le_sum (fun j _ => by nlinarith only [d.qlt j,norm_nonneg (d.q j),mul_nonneg (show 0 ≤ 1-‖d.q j‖ by linarith [d.qlt j]) (show 0 ≤ 1+‖d.q j‖ by positivity)])
    _ = _ := by simp
theorem Ppos (d : Counterexample12) : 0 < d.P := reciprocalLogLoss_pos12 d.mpos _ d.qlt d.qne
theorem rpos (d : Counterexample12) : 0 < d.r := by unfold r; positivity
theorem rsum (d : Counterexample12) : (∑ i, ‖d.y i‖)=(d.m:ℝ)*d.r := by
  have hh : (∑ i, ‖d.y i‖)=(d.m:ℝ)+1 := by simpa [otherBudget] using d.budget
  rw [hh]; unfold r; field_simp [d.mRpos.ne'] <;> ring
theorem Jnorm (d : Counterexample12) : ‖d.J 0‖=endpointPi9 d.h d.w*∏ i, ‖d.y i‖ := by
  unfold J
  rw [norm_mul,Complex.norm_of_nonneg d.kpos.le]
  exact endpointJ_zero9 d.mpos d.a d.apos d.y d.w d.factor (excluded_difference_ne9 _ _ d.excluded)
theorem Pi_le_one (d : Counterexample12) : endpointPi9 d.h d.w ≤ 1 := by
  unfold endpointPi9
  calc
    _ ≤ ∏ _j : Fin d.m, (1:ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (d.qlt j).le)
    _ = _ := by simp
theorem rpow_le_exp (d : Counterexample12) : d.r^d.m ≤ Real.exp 1 := by
  have hb : d.r ≤ Real.exp (1/(d.m:ℝ)) := by unfold r; simpa [add_comm] using Real.add_one_le_exp (1/(d.m:ℝ))
  calc
    _ ≤ Real.exp (1/(d.m:ℝ))^d.m := pow_le_pow_left₀ d.rpos.le hb _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp [d.mRpos.ne']
theorem Jupper (d : Counterexample12) : ‖d.J 0‖ ≤ d.r^d.m := by
  rw [d.Jnorm]
  have hp := normalized_root_prod9 d.mpos d.y d.budget
  calc
    _ ≤ 1*∏ i, ‖d.y i‖ := mul_le_mul_of_nonneg_right d.Pi_le_one (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ _ := by rw [one_mul]; exact hp

theorem ynonzero_of_J (d : Counterexample12) (hJ : d.J 0 ≠ 0) (i : Fin d.m) : d.y i ≠ 0 := by
  intro hi
  have hp : ∏ i, ‖d.y i‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,norm_zero])
  have hj := d.Jnorm
  rw [hp,mul_zero] at hj
  exact hJ (norm_eq_zero.mp hj)
theorem log_exact (d : Counterexample12) (hJ : d.J 0 ≠ 0) :
    Real.log (‖d.J 0‖/d.r^d.m) = -d.D-d.P := by
  rw [d.Jnorm]
  exact log_loss_exact12 (fun i => ‖d.y i‖) d.q d.r d.rpos
    (fun i => norm_pos_iff.mpr (d.ynonzero_of_J hJ i)) d.qne d.rsum

theorem mean_q (d : Counterexample12) : (∑ j, d.q j)=(d.m:ℂ)*(d.A/(d.m:ℂ)) := by
  unfold A arrayA10; field_simp [d.mCne] <;> ring
theorem mean_x (d : Counterexample12) : (∑ j, d.x j)=(d.m:ℂ)*d.lam := by
  unfold x lam A arrayA10; rw [← Finset.mul_sum]; field_simp [d.mCne] <;> ring
theorem devsum (d : Counterexample12) : ∑ j, d.dev j = 0 := mean_centered_sum12 d.x d.lam d.mean_x

theorem Jrescale (d : Counterexample12) : d.J 0=(d.m:ℂ)*∫ t in (-1/(d.m:ℝ))..1, arrayF10 d.x t := by
  have hf (t : ℝ) : arrayF10 d.x t = endpointF9 d.h d.w (t/(d.h)⁻¹) := by
    unfold arrayF10 x endpointF9 q
    apply Finset.prod_congr rfl
    intro j _; push_cast; rw [div_inv_eq_mul]; congr 1; ring
  have hh := intervalIntegral.integral_comp_div (a := -1/(d.m:ℝ)) (b := 1) (endpointF9 d.h d.w) (inv_ne_zero d.hpos.ne')
  unfold J endpointJ9
  rw [sub_zero]
  simp_rw [hf]
  rw [hh]
  have ha : (-1/(d.m:ℝ))/(d.h)⁻¹ = -1/d.k := by unfold k endpointK9; field_simp [d.mRpos.ne',d.hpos.ne'] <;> ring
  have hb : (1:ℝ)/d.h⁻¹ = d.h := by simp [one_div]
  rw [ha,hb,Algebra.smul_def]
  let I : ℂ := ∫ x in (-1/d.k)..d.h, endpointF9 d.h d.w x
  change (d.k:ℂ) * I = (d.m:ℂ) * (((d.h⁻¹ : ℝ):ℂ) * I)
  have hk : (d.k:ℂ) = (d.m:ℂ) * ((d.h⁻¹ : ℝ):ℂ) := by
    unfold k endpointK9
    rw [div_eq_mul_inv] <;> push_cast <;> rfl
  rw [hk, mul_assoc]
end Counterexample12

-- A finite near-equality counterexample is impossible under the actual
-- analytic coefficient estimate and numerical smallness of 1/m.
set_option maxHeartbeats 6000000 in
theorem near_rigid_exclusion12 (d : Counterexample12)
    (hm : 256 ≤ d.m)
    (hh : 9/10 ≤ d.h) (hh' : d.h ≤ 11/10)
    (hr : ∀ i, ‖allRoots8 (d.a:ℂ) d.y i‖ ≤ 11/10)
    (hy : ∀ i, 1/2 ≤ ‖d.y i‖) (hq : ∀ j, 1/2 ≤ ‖d.q j‖)
    (hP : d.P ≤ 1) (hl : ‖d.lam-1‖ ≤ 1/240) (hV : d.V ≤ 1/16)
    (hf0 : 1 ≤ ‖(targetPolynomial (d.a:ℂ) d.y).eval 0‖)
    (hcoef : ‖centeredSecondRatio12 d.m d.lam-1‖ ≤ 1/32)
    (hsize : 128*(Real.exp 4 * (8*(64*6*8^3+16*24*8^4)) + 2*Real.exp 2*720*64^6) ≤ (d.m:ℝ))
    (hmlarge : 5120000 ≤ (d.m:ℝ))
    (helarge : 320000*(1/2:ℝ)^(d.m-1)*(d.m:ℝ) ≤ 1/64) : False := by
  let M : ℝ := d.m
  let K : ℝ := Real.exp 4 * (8*(64*6*8^3+16*24*8^4)) + 2*Real.exp 2*720*64^6
  let C := centeredIntegral12 d.m d.lam
  let L := centeredSecondRatio12 d.m d.lam
  let B := arrayB10 d.dev
  let S := arrayS10 d.dev
  have hM : 0 < M := d.mRpos
  have hM256 : 256 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hK : 0 ≤ K := by unfold K; positivity
  have hS : 0 ≤ S := arrayS_nonneg10 _
  have hV0 : 0 ≤ d.V := div_nonneg hS hM.le
  have hSM : S ≤ M := by
    have hv := (div_le_iff₀ hM).1 hV
    change S ≤ 1/16*M at hv
    linarith
  have hVsum : (∑ j, ‖d.dev j‖) ≤ M/4 := by
    have hsq := sum_abs_sq12 (fun j => ‖d.dev j‖)
    simp only [abs_of_nonneg (norm_nonneg _)] at hsq
    change (∑ j, ‖d.dev j‖)^2 ≤ M*S at hsq
    have hs := (div_le_iff₀ hM).1 hV
    change S ≤ 1/16*M at hs
    have hMS := mul_le_mul_of_nonneg_left hs hM.le
    have hnon : 0 ≤ ∑ j, ‖d.dev j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < (∑ j, ‖d.dev j‖)+M/4 by positivity)
    nlinarith only [hp,hsq,hMS]
  have hd (j : Fin d.m) : ‖d.dev j‖ ≤ 4 := by
    have hx : ‖d.x j‖ ≤ 2 := by
      unfold Counterexample12.x; rw [norm_mul,Complex.norm_of_nonneg d.hpos.le]
      nlinarith only [hh',mul_le_mul_of_nonneg_left (d.qlt j).le d.hpos.le]
    exact (norm_sub_le _ _).trans (by linarith [centered_lam_bound12 d.lam (by linarith : ‖d.lam-1‖≤1/4)])
  have hC := centeredC_lower12 (by omega : 2≤d.m) d.lam hl
  have hCn : C ≠ 0 := norm_pos_iff.mp (by linarith)
  have hInt := centered_integral_second_order12 (by omega : 32≤d.m) d.x d.lam (by linarith) d.devsum hd hSM hVsum
  rw [← d.Jrescale] at hInt
  change ‖d.J 0-C+(d.m:ℂ)/2*B*centeredSecondIntegral12 d.m d.lam‖ ≤ K*S/M^3 at hInt
  have hcorr : B*L*C/((2:ℂ)*(M:ℂ)^2)=(d.m:ℂ)/2*B*centeredSecondIntegral12 d.m d.lam := by
    have hc : centeredIntegral12 d.m d.lam ≠ 0 := hCn
    dsimp [L,centeredSecondRatio12,M,C]
    field_simp [d.mCne,hc] <;> ring
  have hlog := relative_log_correction12 (d.J 0) C B L M S K hM256 hS hSM (arrayB_norm10 _) hC hK hsize hcoef (by simpa only [hcorr] using hInt)
  have hExact := d.log_exact hlog.1
  have hcLog := centered_log_lower12 (by omega : 2≤d.m) (d.lam-1) hl
  rw [show 1+(d.lam-1)=d.lam by ring] at hcLog
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at hcLog
  change (1/4:ℝ)*d.T-d.I ≤ Real.log (‖C‖/d.r^d.m) at hcLog
  have hsplit : Real.log (‖d.J 0‖/d.r^d.m) = Real.log (‖d.J 0‖/‖C‖)+Real.log (‖C‖/d.r^d.m) := by
    rw [Real.log_div (norm_ne_zero_iff.mpr hlog.1) (pow_ne_zero _ d.rpos.ne'),
      Real.log_div (norm_ne_zero_iff.mpr hlog.1) (norm_ne_zero_iff.mpr hCn),
      Real.log_div (norm_ne_zero_iff.mpr hCn) (pow_ne_zero _ d.rpos.ne')]; ring
  have hphase (j : Fin d.m) : 1/4 ≤ (d.q j).re :=
    reciprocal_phase_quarter12 d.h (11/10) (d.q j) (d.w j) hh hh' (by norm_num) (by norm_num)
      (norm_pos_iff.mpr (d.qne j)) (d.qlt j).le (critical_max_norm12 d.weights _ hr j) (d.qlin j)
  let mu := d.A/(d.m:ℂ)
  have hsign := centered_phase_sign12 d.q mu (1/4) (by norm_num) (fun j => (d.qlt j).le) d.qne hphase d.mean_q
  have hLam : d.lam=(d.h:ℂ)*mu := by unfold Counterexample12.lam mu; ring
  have him : d.lam.im=d.h*mu.im := by rw [hLam]; simp [Complex.mul_im]
  have hdev (j : Fin d.m) : d.dev j=(d.h:ℂ)*(d.q j-mu) := by unfold Counterexample12.dev Counterexample12.x; rw [hLam]; ring
  have hscaleS : S=d.h^2*∑ j, ‖d.q j-mu‖^2 := by dsimp [S,arrayS10]; simp_rw [hdev,norm_mul,Complex.norm_of_nonneg d.hpos.le,mul_pow,Finset.mul_sum]
  have hscaleB : B=(d.h:ℂ)^2*∑ j, (d.q j-mu)^2 := by dsimp [B,arrayB10]; simp_rw [hdev,mul_pow,Finset.mul_sum]
  have hscaleRe : B.re=d.h^2*(∑ j, (d.q j-mu)^2).re := by
    rw [hscaleB,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hsign' := mul_le_mul_of_nonneg_left hsign (sq_nonneg d.h)
  change d.h^2*((1/4)*(∑ j, ‖d.q j-mu‖^2)-M*mu.im^2-2*d.P) ≤ d.h^2*(-((∑ j, (d.q j-mu)^2).re)) at hsign'
  have hI : d.I=d.h^2*mu.im^2 := by unfold Counterexample12.I; rw [him,mul_pow]
  have hh2 : d.h^2 ≤ 4 := by nlinarith only [mul_nonneg (show 0 ≤ 2-d.h by linarith) (show 0 ≤ 2+d.h by positivity)]
  have hsign'' : (1/4)*S-M*d.I-8*d.P ≤ -B.re := by
    have h1 : d.h^2*(2*d.P) ≤ 8*d.P := by nlinarith only [mul_le_mul_of_nonneg_right hh2 d.Ppos.le]
    calc
      (1/4)*S-M*d.I-8*d.P ≤ d.h^2*((1/4)*(∑ j, ‖d.q j-mu‖^2)-M*mu.im^2-2*d.P) := by rw [hscaleS,hI]; nlinarith only [h1]
      _ ≤ _ := hsign'.trans_eq (by rw [hscaleRe]; ring)
  have hsignDiv := mul_le_mul_of_nonneg_right hsign'' (show 0 ≤ 1/(2*M^2) by positivity)
  have hsignDiv' : S/(8*M^2)-d.I/(2*M)-4*d.P/M^2 ≤ -B.re/(2*M^2) := by
    convert hsignDiv using 1 <;> field_simp [hM.ne'] <;> ring
  have hVI : S/M^2=d.V/M := by unfold Counterexample12.V; dsimp [S,M]; ring
  have hIm : d.I/(2*M) ≤ d.I := by
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2*M by linarith) (show 0 ≤ d.I by unfold Counterexample12.I; positivity)]
  have hA : d.D+d.P+(1/16)*d.T+(1/16)*(d.V/M) ≤ 2*d.I+(4/M^2)*d.P := by
    have hJ := hlog.2
    rw [hsplit] at hExact
    have hEq : S/(8*M^2)-S/(16*M^2)=(1/16)*(d.V/M) := by rw [← hVI]; ring
    have hT : 0 ≤ d.T := by unfold Counterexample12.T; positivity
    have hPq : 4*d.P/M^2=(4/M^2)*d.P := by ring
    linarith only [hcLog,hJ,hExact,hsignDiv',hEq,hIm,hT,hPq]
  have hD : 0 ≤ d.D := rootLogLoss_nonneg12 _ _ (fun j => by linarith [hy j]) d.rpos
  have hr1 : 1 ≤ d.r := by unfold Counterexample12.r; have := div_nonneg (show (0:ℝ)≤1 by norm_num) hM.le; linarith
  have hr2 : d.r ≤ 2 := by unfold Counterexample12.r; have hh := (div_le_iff₀ hM).2 (show (1:ℝ)≤1*M by linarith); linarith
  have hy2 (j : Fin d.m) : ‖d.y j‖ ≤ 2 := by
    have hj : ‖d.y j‖ ≤ 11/10 := by simpa only [allRoots8_succ] using hr j.succ
    linarith
  have hIbound := scaled_imag_bound12 d.mpos d.a d.h d.r d.y d.w d.q d.apos d.hpos.le (by linarith) hr1 hr2 hy hy2 hq (fun j => (d.qlt j).le) d.qinv d.factor hf0
  change d.I ≤ 40000*(d.D/M+d.P^2/M^2+d.W^d.m) at hIbound
  have hW := critical_second_from_centered12 d.mpos d.h d.q d.w d.lam hq d.qinv d.devsum
  change d.W ≤ 4*(‖d.lam-1‖^2+d.V) at hW
  have hW0 : 0 ≤ d.W := by unfold Counterexample12.W; positivity
  have hl2 : ‖d.lam-1‖^2 ≤ (1/240:ℝ)^2 := by gcongr
  have hWsmall : d.W ≤ 1/2 := by linarith only [hW,hV,hl2]
  have hlEq : ‖d.lam-1‖^2=d.T+d.I := by unfold Counterexample12.T Counterexample12.I; rw [Complex.sq_norm,Complex.normSq_apply]; simp; ring
  rw [hlEq] at hW
  let e : ℝ := (1/2)^(d.m-1)
  have he : 0 ≤ e := by unfold e; positivity
  have hPow : d.W^d.m ≤ e*d.W := by
    have hp := small_power_absorb12 (d.m-1) d.W hW0 hWsmall
    rw [Nat.sub_add_cancel (by omega : 1≤d.m)] at hp
    exact hp
  have hIbound' : d.I ≤ 40000*(d.D/M+d.P^2/M^2+e*d.W) := by linarith only [hIbound,mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤40000)]
  have he1 : 320000*e*M ≤ 1/64 := helarge
  have he0 : 40000*e*4 ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ M by linarith) (show 0 ≤ 320000*e by positivity)
    nlinarith only [he1,hh]
  have hMlarge : 2*40000/M ≤ 1/64 := (div_le_iff₀ hM).2 (by linarith only [hmlarge])
  have hp : 2*(1/64:ℝ)+4/M^2 ≤ 1/2 := by
    have hh : 4/M^2 ≤ 1/4 := (div_le_iff₀ (sq_pos_of_pos hM)).2 (by nlinarith only [sq_nonneg (M-256),hM256])
    linarith
  exact stability_finite_contradiction12 d.D d.P d.T d.V d.I d.W M 40000 4 (1/16) 2 (4/M^2) e (1/64)
    hD d.Ppos hP (by unfold Counterexample12.T; positivity) hV0 (by unfold Counterexample12.I; positivity) hW0
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) he (by norm_num)
    hA hIbound' (by simpa [add_assoc,add_comm,add_left_comm] using hW) he0 hMlarge (by convert he1 using 1 <;> ring) (by norm_num) hp

/-! Bounded positive-scale rigidity: the manuscript's weak-limit argument is
expressed using finite moment estimates. -/
namespace Counterexample12

def alpha (d : Counterexample12) : ℂ := d.A/(d.m:ℂ)
def beta (d : Counterexample12) : ℂ := d.B/(d.m:ℂ)
def imagSq (d : Counterexample12) : ℝ := (∑ j, (d.q j).im^2)/(d.m:ℝ)
def E (d : Counterexample12) : ℂ := (∑ j, d.w j)/(d.m:ℂ)

theorem k_h (d : Counterexample12) : d.k*d.h=(d.m:ℝ) := by unfold k endpointK9; field_simp [d.hpos.ne']
theorem a_eq (d : Counterexample12) : d.a=d.h*d.r := by
  unfold h r realCentre8; field_simp [d.mRpos.ne',show (d.m:ℝ)+1≠0 by positivity] <;> ring

theorem A_k (d : Counterexample12) : d.A/(d.k:ℂ)=(d.h:ℂ)*d.alpha := by
  unfold k endpointK9 alpha; push_cast; field_simp [d.mCne,Complex.ofReal_ne_zero.mpr d.hpos.ne'] <;> ring

theorem B_k (d : Counterexample12) : d.B/(d.k:ℂ)=(d.h:ℂ)*d.beta := by
  unfold k endpointK9 beta; push_cast; field_simp [d.mCne,Complex.ofReal_ne_zero.mpr d.hpos.ne'] <;> ring

theorem alpha_norm (d : Counterexample12) : ‖d.alpha‖ ≤ 1 := by
  unfold alpha A arrayA10
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ d.mRpos).2
  rw [one_mul]
  calc
    _ ≤ ∑ j, ‖d.q j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d.m, (1:ℝ) := Finset.sum_le_sum (fun j _ => (d.qlt j).le)
    _ = _ := by simp

theorem beta_norm (d : Counterexample12) : ‖d.beta‖ ≤ 1 := by
  unfold beta B
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_iff₀ d.mRpos).2 (by simpa using (arrayB_norm10 d.q).trans d.Sbound)

theorem mean_end_norm (d : Counterexample12) : ‖1-(d.h:ℂ)*d.alpha‖ ≤ 1+d.h/(d.m:ℝ) := by
  have hx (j : Fin d.m) : ‖1-(d.h:ℂ)*d.q j‖ ≤ ‖d.w j‖ := by
    rw [d.qlin j,show 1-(1+d.w j*d.q j)=-(d.w j*d.q j) by ring,norm_neg,norm_mul]
    simpa using mul_le_mul_of_nonneg_left (d.qlt j).le (norm_nonneg (d.w j))
  have hs : (∑ j, (1-(d.h:ℂ)*d.q j))/(d.m:ℂ)=1-(d.h:ℂ)*d.alpha := by
    unfold alpha A arrayA10
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [d.mCne] <;> ring
  rw [← hs,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ d.mRpos).2
  have hsum := (norm_sum_le Finset.univ (fun j => 1-(d.h:ℂ)*d.q j)).trans (Finset.sum_le_sum (fun j _ => hx j))
  have he : (1+d.h/(d.m:ℝ))*(d.m:ℝ)=(d.m:ℝ)+d.h := by field_simp [d.mRpos.ne'] <;> ring
  rw [he]; exact hsum.trans d.wbudget

theorem second_mean_lower (d : Counterexample12) (R : ℝ) (hR : d.h≤R) :
    1/(2*(2*(1+2*R))^2) ≤ d.S/(d.m:ℝ) := by
  let L := 1+2*R
  let r : Fin d.m → ℝ := fun j => ‖(d.h:ℂ)-d.w j‖
  have hRpos : 0<R := d.hpos.trans_le hR
  have hL : 0<L := by dsimp [L]; positivity
  have hrsum : (∑ j, r j) ≤ (d.m:ℝ)*L := by
    have hh : (∑ j, r j) ≤ ∑ j, (d.h+‖d.w j‖) := Finset.sum_le_sum (fun j _ => by simpa [r,abs_of_pos d.hpos] using norm_sub_le (d.h:ℂ) (d.w j))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have h1 : 1≤(d.m:ℝ) := by exact_mod_cast d.mpos
    dsimp [L]
    nlinarith only [hh,d.wbudget,mul_le_mul_of_nonneg_left hR d.mRpos.le,mul_le_mul_of_nonneg_right h1 hRpos.le,hR]
  have hs := reciprocal_second_budget12 r L hL (fun j => by
    change 0 < ‖(d.h:ℂ)-d.w j‖
    exact (by norm_num : (0:ℝ)<1).trans (d.excluded j)) hrsum
  have he : (∑ j, (r j)⁻¹^2)=d.S := by unfold S arrayS10 q reciprocal8; simp [r,norm_inv]
  rw [he] at hs
  apply (le_div_iff₀ d.mRpos).2
  change 1/(2*(2*L)^2)*(d.m:ℝ) ≤ d.S
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (show 0<2*(2*L)^2 by positivity)).2
  nlinarith only [hs]

theorem imagSq_bound (d : Counterexample12) (R : ℝ) (hR : d.h≤R) :
    d.imagSq ≤ 2*(1+R)/d.h*(1/(d.m:ℝ)+d.alpha.re) := by
  have hx (j : Fin d.m) : ‖1-(d.h:ℂ)*d.q j‖ ≤ ‖d.w j‖ := by
    rw [d.qlin j,show 1-(1+d.w j*d.q j)=-(d.w j*d.q j) by ring,norm_neg,norm_mul]
    simpa using mul_le_mul_of_nonneg_left (d.qlt j).le (norm_nonneg (d.w j))
  have hnorm (j : Fin d.m) : ‖1-(d.h:ℂ)*d.q j‖ ≤ 1+R := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_of_nonneg d.hpos.le]
    nlinarith only [mul_le_mul_of_nonneg_left (d.qlt j).le d.hpos.le,hR]
  have hp (j : Fin d.m) : d.h^2*(d.q j).im^2 ≤ 2*(1+R)*(‖d.w j‖-1+d.h*(d.q j).re) := by
    have hh := imaginary_square_deficit12 ((d.h:ℂ)*d.q j) (1+R) (hnorm j)
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,Complex.sub_re,Complex.one_re] at hh
    have hR' : 0≤2*(1+R) := by linarith [d.hpos]
    have h := mul_le_mul_of_nonneg_left (hx j) hR'
    nlinarith only [hh,h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Complex.re_sum] at hs
  have hA : d.A.re=(d.m:ℝ)*d.alpha.re := by
    unfold alpha
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
    field_simp [d.mRpos.ne']
  change d.h^2*(∑ j, (d.q j).im^2) ≤ 2*(1+R)*((∑ j, ‖d.w j‖)-(d.m:ℝ)+d.h*d.A.re) at hs
  have hb := mul_le_mul_of_nonneg_left d.wbudget (show 0≤2*(1+R) by linarith [d.hpos])
  unfold imagSq
  apply (div_le_iff₀ d.mRpos).2
  have hh : (2*(1+R)/d.h*(1/(d.m:ℝ)+d.alpha.re))*(d.m:ℝ) = 2*(1+R)/d.h*(1+d.A.re) := by rw [hA]; field_simp [d.hpos.ne',d.mRpos.ne'] <;> ring
  rw [hh]
  have hright : (2*(1+R)/d.h*(1+d.A.re))*d.h^2 = 2*(1+R)*(d.h+d.h*d.A.re) := by field_simp [d.hpos.ne'] <;> ring
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_right hbad (sq_pos_of_pos d.hpos)
  rw [hright] at hbad'
  nlinarith only [hs,hb,hbad']

theorem beta_real (d : Counterexample12) : d.beta.re=d.S/(d.m:ℝ)-2*d.imagSq := by
  unfold beta B S imagSq arrayB10 arrayS10
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  have hp (j : Fin d.m) : (d.q j^2).re=‖d.q j‖^2-2*(d.q j).im^2 := by rw [pow_two,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
  simp_rw [hp,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem beta_imag (d : Counterexample12) : d.beta.im^2 ≤ 4*d.imagSq := by
  have hp (j : Fin d.m) : |(d.q j^2).im| ≤ 2*|(d.q j).im| := by
    rw [pow_two,Complex.mul_im,show (d.q j).re*(d.q j).im+(d.q j).im*(d.q j).re=2*((d.q j).re*(d.q j).im) by ring,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
    have h := (Complex.abs_re_le_norm (d.q j)).trans (d.qlt j).le
    have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (d.q j).im)
    linarith only [hh]
  have hs : |d.B.im| ≤ 2*∑ j, |(d.q j).im| := by
    unfold B arrayB10; rw [Complex.im_sum,Finset.mul_sum]
    have hn : |∑ j, (d.q j^2).im| ≤ ∑ j, |(d.q j^2).im| := by
      simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => (d.q j^2).im)
    exact hn.trans (Finset.sum_le_sum (fun j _ => hp j))
  have hsq := sum_abs_sq12 (fun j => (d.q j).im)
  have hn : 0≤2*∑ j, |(d.q j).im| := by positivity
  have hh := mul_le_mul hs hs (abs_nonneg _) hn
  have hB : d.B.im^2 ≤ 4*(d.m:ℝ)*∑ j, (d.q j).im^2 := by
    nlinarith only [hh,hsq,sq_abs d.B.im]
  unfold beta imagSq
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos d.mRpos)).2
  convert hB using 1 <;> field_simp [d.mRpos.ne'] <;> ring

end Counterexample12

-- Useful sequence normalization facts.
theorem counterexample_inv_m_limit12 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) :
    Tendsto (fun n => 1/((d n).m:ℝ)) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)

theorem counterexample_r_limit12 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) : Tendsto (fun n => (d n).r) atTop (𝓝 1) := by
  simpa [Counterexample12.r] using (tendsto_const_nhds (x := (1:ℝ))).add (counterexample_inv_m_limit12 d hm)

theorem counterexample_a_limit12 (d : ℕ → Counterexample12) (H : ℝ)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H)) :
    Tendsto (fun n => (d n).a) atTop (𝓝 H) := by
  simpa only [Counterexample12.a_eq,mul_one] using hh.mul (counterexample_r_limit12 d hm)

theorem counterexample_k_limit12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H)) :
    Tendsto (fun n => (d n).k) atTop atTop := by
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  apply tendsto_atTop.2
  intro M
  filter_upwards [hmR.eventually (eventually_ge_atTop (max M 0*(2*H))),hh.eventually (eventually_lt_nhds (show H<2*H by linarith))] with n hn hhn
  have hx := mul_le_mul_of_nonneg_left hhn.le (show 0 ≤ max M 0 from le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_right (le_max_left M 0) (d n).hpos.le
  have hk := (d n).k_h
  by_contra! hbad
  have := mul_lt_mul_of_pos_right hbad (d n).hpos
  linarith

-- Exponential tails for every fixed b>0 and small cutoff, as in the manuscript.
set_option maxHeartbeats 2000000 in
theorem counterexample_middle_tail_limit12 (d : ℕ → Counterexample12) (H b δ : ℝ)
    (Hpos : 0<H) (hb : 0<b) (hbH : b<H) (hδ : 0<δ) (hδH : δ<H-b)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H)) :
    (∀ᶠ n in atTop, δ≤(d n).h-b) ∧
    Tendsto (fun n => (d n).k*∫ x in δ..((d n).h-b), ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
  let η := min (δ/(2*H)) (b/(2*H))
  let c := (η^3/(2*(2*H+3)^2))*((H/2)^2/2/(2*(1+2*(2*H)))^2)
  have hη : 0<η := by dsimp [η]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hlo := hh.eventually (eventually_gt_nhds (show H/2<H by linarith))
  have hhi := hh.eventually (eventually_lt_nhds (show H<2*H by linarith))
  have hT : ∀ᶠ n in atTop, δ≤(d n).h-b := (hh.eventually (eventually_gt_nhds (show δ+b<H by linarith))).mono (fun _ h => by linarith)
  refine ⟨hT,?_⟩
  have hlim : Tendsto (fun n => (4*Real.exp (2*H))*((d n).m:ℝ)*(Real.exp (-c))^((d n).m)) atTop (𝓝 0) := by
    have hp : Real.exp (-c)<1 := by simpa using Real.exp_lt_exp.mpr (show -c<0 by linarith)
    have hh := (tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos (-c)).le hp).comp hm
    simpa [mul_assoc] using (tendsto_const_nhds (x := 4*Real.exp (2*H))).mul hh
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hlo,hhi,hT] with n hnlo hnhi hnT
  let e := d n
  have hηδ : η≤δ/e.h := (min_le_left _ _).trans (div_le_div_of_nonneg_left hδ.le e.hpos hnhi.le)
  have hηb : η≤b/e.h := (min_le_right _ _).trans (div_le_div_of_nonneg_left hb.le e.hpos hnhi.le)
  have hηT : (e.h-b)/e.h≤1-η := by rw [sub_div,div_self e.hpos.ne']; linarith
  have htail := reciprocal_middle_tail12 e.mpos e.h (H/2) (2*H) δ (e.h-b) η e.w (by positivity) hnlo.le hnhi.le hη hnT hηδ hηT e.excluded e.wbudget
  change (∫ x in δ..(e.h-b), ‖arrayF10 e.q x‖) ≤ _ at htail
  have hnorm : 0≤∫ x in δ..(e.h-b), ‖arrayF10 e.q x‖ := intervalIntegral.integral_nonneg hnT (fun x _ => norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg e.kpos.le hnorm)]
  have hfac : e.k*(e.h-b-δ)≤4*(e.m:ℝ) := by
    have hk := e.k_h
    have h1 : e.h-b-δ≤e.h := by linarith
    have hp := mul_le_mul_of_nonneg_left h1 e.kpos.le
    nlinarith only [hk,hp,e.mRpos]
  have hE : Real.exp (2*H-(η^3/(2*(2*H+3)^2))*((H/2)^2*((e.m:ℝ)/2)/(2*(1+2*(2*H)))^2)) = Real.exp (2*H)*(Real.exp (-c))^e.m := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1; dsimp [c]; ring
  rw [hE] at htail
  calc
    _ ≤ e.k*((e.h-b-δ)*(Real.exp (2*H)*(Real.exp (-c))^e.m)) := mul_le_mul_of_nonneg_left htail e.kpos.le
    _ = (e.k*(e.h-b-δ))*(Real.exp (2*H)*(Real.exp (-c))^e.m) := by ring
    _ ≤ 4*(e.m:ℝ)*(Real.exp (2*H)*(Real.exp (-c))^e.m) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem counterexample_moving_lower12 (d : ℕ → Counterexample12) (H b : ℝ)
    (Hpos : 0<H) (hb : 0<b) (hbH : b<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (α β : ℂ) (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 α))
    (hβ : Tendsto (fun n => (d n).beta) atTop (𝓝 β)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤‖(d n).J b‖ := by
  have hi := counterexample_inv_m_limit12 d hm
  have hk := counterexample_k_limit12 d H Hpos hm hh
  have hhC : Tendsto (fun n => ((d n).h:ℂ)) atTop (𝓝 (H:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hA : Tendsto (fun n => (d n).A/((d n).k:ℂ)) atTop (𝓝 ((H:ℂ)*α)) := by simpa only [Counterexample12.A_k] using hhC.mul hα
  have hB : Tendsto (fun n => (d n).B/((d n).k:ℂ)) atTop (𝓝 ((H:ℂ)*β)) := by simpa only [Counterexample12.B_k] using hhC.mul hβ
  have hS : ∀ᶠ n in atTop, (d n).S ≤ (2*H)*(d n).k := by
    filter_upwards [hh.eventually (eventually_lt_nhds (show H<2*H by linarith))] with n hn
    have he := (d n).k_h
    have hp := mul_le_mul_of_nonneg_left hn.le (d n).kpos.le
    linarith only [he,hp,(d n).Sbound]
  let δ₀ := (H-b)/2
  have hδ : 0<δ₀ := by dsimp [δ₀]; linarith
  have hTail : ∀ δ : ℝ, 0<δ → δ≤δ₀ →
      (∀ᶠ n in atTop, δ≤(d n).h-b) ∧
      Tendsto (fun n => (d n).k*∫ x in δ..((d n).h-b), ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
    intro δ hδ' hδ''
    exact counterexample_middle_tail_limit12 d H b δ Hpos hb hbH hδ' (by dsimp [δ₀] at hδ''; linarith) hm hh
  have hEndpoint := moving_endpoint_complete11 (fun n => (d n).m) (fun n => (d n).q)
    (fun n => (d n).k) (fun n => (d n).h-b) (2*H) δ₀ (fun n j => ((d n).qlt j).le)
    (by positivity) hδ hk (Eventually.of_forall (fun n => (d n).are)) hS hTail
  have hAnorm : ‖1-(H:ℂ)*α‖ ≤ 1 := by
    have hl := ((tendsto_const_nhds (x := (1:ℂ))).sub (hhC.mul hα)).norm
    have hu : Tendsto (fun n => 1+(d n).h/((d n).m:ℝ)) atTop (𝓝 (1:ℝ)) := by
      simpa [div_eq_mul_inv,one_div] using (tendsto_const_nhds (x := (1:ℝ))).add (hh.mul hi)
    exact le_of_tendsto_of_tendsto hl hu (Eventually.of_forall (fun n => (d n).mean_end_norm))
  by_cases hα0 : α=0
  · have hβre := Complex.continuous_re.continuousAt.tendsto.comp hβ
    have hβim := Complex.continuous_im.continuousAt.tendsto.comp hβ
    have hαre : Tendsto (fun n => (d n).alpha.re) atTop (𝓝 0) := by simpa [hα0] using Complex.continuous_re.continuousAt.tendsto.comp hα
    have hImSq : Tendsto (fun n => (d n).imagSq) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => 2*(1+2*H)/(d n).h*(1/((d n).m:ℝ)+(d n).alpha.re)) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := 2*(1+2*H))).div hh Hpos.ne').mul (hi.add hαre))
      apply squeeze_zero_norm' _ hlim
      filter_upwards [hh.eventually (eventually_lt_nhds (show H<2*H by linarith))] with n hn
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold Counterexample12.imagSq; positivity)]
      exact (d n).imagSq_bound (2*H) hn.le
    have hβim0 : β.im=0 := by
      have hle : β.im^2 ≤ 0 := le_of_tendsto_of_tendsto (hβim.pow 2) (by simpa using (tendsto_const_nhds (x := (4:ℝ))).mul hImSq) (Eventually.of_forall (fun n => (d n).beta_imag))
      have hz : β.im * β.im = 0 := by simpa only [pow_two] using le_antisymm hle (sq_nonneg β.im)
      exact (mul_eq_zero.mp hz).elim id id
    let c := 1/(2*(2*(1+2*(2*H)))^2)
    have hc : 0<c := by dsimp [c]; positivity
    have hlower : c≤β.re := by
      have hhlim : Tendsto (fun n => (d n).beta.re+2*(d n).imagSq) atTop (𝓝 β.re) := by simpa using hβre.add ((tendsto_const_nhds (x := (2:ℝ))).mul hImSq)
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hhlim
      filter_upwards [hh.eventually (eventually_lt_nhds (show H<2*H by linarith))] with n hn
      rw [(d n).beta_real]
      have hlow := (d n).second_mean_lower (2*H) hn.le
      change c≤(d n).S/((d n).m:ℝ) at hlow
      linarith only [hlow]
    have hβreal : β=(β.re:ℂ) := by apply Complex.ext <;> simp [hβim0]
    have hτ : 0<H*β.re := mul_pos Hpos (hc.trans_le hlower)
    have hA0 : Tendsto (fun n => (d n).A/((d n).k:ℂ)) atTop (𝓝 0) := by simpa [hα0] using hA
    have hB0 : Tendsto (fun n => (d n).B/((d n).k:ℂ)) atTop (𝓝 ((H*β.re:ℝ):ℂ)) := by
      rw [Complex.ofReal_mul,← hβreal]; exact hB
    have hdiv := hEndpoint.2 (H*β.re) hτ hA0 hB0
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [hdiv.eventually (eventually_ge_atTop 1)] with n hn
    change 1≤(d n).k*‖endpointJ9 (d n).h (d n).w b‖ at hn
    simpa only [Counterexample12.J,norm_mul,Complex.norm_of_nonneg (d n).kpos.le] using hn
  · have hs := mul_le_mul hAnorm hAnorm (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    have he : ‖1-(H:ℂ)*α‖^2=1-2*H*α.re+H^2*‖α‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]; ring
    have hpos : 0<((H:ℂ)*α).re := by
      have hp : 0<H^2*‖α‖^2 := mul_pos (sq_pos_of_pos Hpos) (sq_pos_of_pos (norm_pos_iff.mpr hα0))
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith only [he,hs,hp]
    let l := (H:ℂ)*α
    have hl := hEndpoint.1 l hpos hA
    have hln : l≠0 := by intro he; change 0<l.re at hpos; rw [he,Complex.zero_re] at hpos; exact (lt_irrefl 0) hpos
    have hlim : 0<‖Complex.exp l/l‖ := norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) hln)
    refine ⟨‖Complex.exp l/l‖/2,by positivity,?_⟩
    have ht := hl.norm.eventually (eventually_gt_nhds (show ‖Complex.exp l/l‖/2<‖Complex.exp l/l‖ by linarith))
    exact ht.mono (fun n hn => by exact hn.le)

-- The moved product forces radial L1 convergence, with no probability-measure
-- compactness assumption. The only extracted limits are two complex means.
set_option maxHeartbeats 3000000 in
theorem counterexample_radial_limits12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (hlow : ∀ b : ℝ, 0<b → b<H → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤‖(d n).J b‖) :
    Tendsto (fun n => (d n).qloss) atTop (𝓝 0) ∧ Tendsto (fun n => (d n).radial) atTop (𝓝 0) := by
  have ha := counterexample_a_limit12 d H hm hh
  have hi := counterexample_inv_m_limit12 d hm
  have hbound (b : ℝ) (hb : 0<b) (hbH : b<H) (e : ℝ) (he : 0≤e) :
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
        (d n).qloss ≤ b+(1-Real.log c)/((d n).m:ℝ) ∧
        e*(d n).radial ≤ b+(1-Real.log c)/((d n).m:ℝ)+e^2*(2+1/((d n).m:ℝ)+b)+e*b := by
    obtain ⟨c,hc,hJ⟩ := hlow b hb hbH
    refine ⟨c,hc,?_⟩
    filter_upwards [hJ,ha.eventually (eventually_gt_nhds hbH)] with n hJn han
    let z := d n
    have hJn' : c≤z.k*‖endpointJ9 z.h z.w b‖ := by
      change c ≤ ‖z.J b‖ at hJn
      unfold Counterexample12.J at hJn
      rwa [norm_mul,Complex.norm_of_nonneg z.kpos.le] at hJn
    have hLoss := normalized_moving_losses12 z.mpos z.a b c z.apos hb.le han.le hc z.y z.w z.budget z.factor (excluded_difference_ne9 _ _ z.excluded) hJn'
    change reciprocalRadialLoss12 z.q+rootSqrtLoss12 (fun j => ‖z.y j‖) b ≤ 1+(z.m:ℝ)*b-Real.log c at hLoss
    have hQ : 0≤reciprocalRadialLoss12 z.q := Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (z.qlt j).le)
    have hR : 0≤rootSqrtLoss12 (fun j => ‖z.y j‖) b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum : (∑ j, ‖z.y j‖)=(z.m:ℝ)+1 := by simpa [otherBudget] using z.budget
    have hr := radial_sum_loss12 (fun j => ‖z.y j‖) b e (fun _ => norm_nonneg _) hb.le he hsum
    constructor
    · unfold Counterexample12.qloss
      apply (div_le_iff₀ z.mRpos).2
      have heq : (b+(1-Real.log c)/(z.m:ℝ))*(z.m:ℝ)=1+(z.m:ℝ)*b-Real.log c := by field_simp [z.mRpos.ne'] <;> ring
      rw [heq]; linarith only [hLoss,hR]
    · unfold Counterexample12.radial
      rw [← mul_div_assoc]
      apply (div_le_iff₀ z.mRpos).2
      have heq : (b+(1-Real.log c)/(z.m:ℝ)+e^2*(2+1/(z.m:ℝ)+b)+e*b)*(z.m:ℝ)=
          1+(z.m:ℝ)*b-Real.log c+e^2*((z.m:ℝ)+1+(z.m:ℝ)*b+(z.m:ℝ))+(z.m:ℝ)*(e*b) := by field_simp [z.mRpos.ne'] <;> ring
      rw [heq]; linarith only [hLoss,hQ,hr]
  constructor
  · apply tendsto_order.2
    constructor
    · intro x hx
      exact Eventually.of_forall (fun n => hx.trans_le (div_nonneg (Finset.sum_nonneg (fun j _ => sub_nonneg.mpr ((d n).qlt j).le)) (d n).mRpos.le))
    · intro x hx
      let b := min (H/2) (x/2)
      have hb : 0<b := by dsimp [b]; positivity
      have hbH : b<H := (min_le_left _ _).trans_lt (by linarith)
      have hbx : b<x := (min_le_right _ _).trans_lt (by linarith)
      obtain ⟨c,hc,hineq⟩ := hbound b hb hbH 0 (by norm_num)
      have hlim : Tendsto (fun n => b+(1-Real.log c)/((d n).m:ℝ)) atTop (𝓝 b) := by
        simpa [div_eq_mul_inv,one_div] using (tendsto_const_nhds (x := b)).add ((tendsto_const_nhds (x := 1-Real.log c)).mul hi)
      filter_upwards [hineq,hlim.eventually (eventually_lt_nhds hbx)] with n hn hn'
      exact hn.1.trans_lt hn'
  · apply tendsto_order.2
    constructor
    · intro x hx
      exact Eventually.of_forall (fun n => hx.trans_le (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (d n).mRpos.le))
    · intro x hx
      let e := min (1:ℝ) (x/16)
      let b := min (H/2) (min (1:ℝ) (e*x/8))
      have he : 0<e := by dsimp [e]; positivity
      have he1 : e≤1 := min_le_left _ _
      have hex : e≤x/16 := min_le_right _ _
      have hb : 0<b := by dsimp [b]; positivity
      have hbH : b<H := (min_le_left _ _).trans_lt (by linarith)
      have hb1 : b≤1 := (min_le_right _ _).trans (min_le_left _ _)
      have hbx : b≤e*x/8 := (min_le_right _ _).trans (min_le_right _ _)
      have hsmall : b+e^2*(2+b)+e*b<e*x := by
        have h1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg e)
        have h2 := mul_le_mul_of_nonneg_right he1 hb.le
        have h3 := mul_le_mul_of_nonneg_left hex he.le
        nlinarith only [h1,h2,h3,hbx,mul_pos he hx]
      obtain ⟨c,hc,hineq⟩ := hbound b hb hbH e he.le
      have hlim : Tendsto (fun n => b+(1-Real.log c)/((d n).m:ℝ)+e^2*(2+1/((d n).m:ℝ)+b)+e*b) atTop (𝓝 (b+e^2*(2+b)+e*b)) := by
        have h1 := (tendsto_const_nhds (x := b)).add ((tendsto_const_nhds (x := 1-Real.log c)).mul hi)
        have h2 := (tendsto_const_nhds (x := e^2)).mul (((tendsto_const_nhds (x := (2:ℝ))).add hi).add (tendsto_const_nhds (x := b)))
        simpa [div_eq_mul_inv,one_div] using (h1.add h2).add (tendsto_const_nhds (x := e*b))
      filter_upwards [hineq,hlim.eventually (eventually_lt_nhds hsmall)] with n hn hn'
      exact lt_of_mul_lt_mul_left (hn.2.trans_lt hn') he.le

namespace Counterexample12

theorem root_direction (d : Counterexample12) (i : Fin d.m) : d.y i=(‖d.y i‖:ℂ)*d.v i := by
  by_cases hy : d.y i=0
  · simp [hy]
  · rw [d.direction i hy,unitDirection7]
    have hn : (‖d.y i‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    field_simp [hn] <;> ring

theorem root_centroid_bound (d : Counterexample12) : ‖d.E‖ ≤ (d.a+1)/(d.m:ℝ)+d.radial := by
  have hpoint (i : Fin d.m) : ‖d.y i-d.v i‖ ≤ |‖d.y i‖-1| := by
    have he : d.y i-d.v i=((‖d.y i‖-1:ℝ):ℂ)*d.v i := by
      calc
        _ = (‖d.y i‖:ℂ)*d.v i-d.v i := congrArg (fun z : ℂ => z-d.v i) (d.root_direction i)
        _ = _ := by push_cast; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.direction_norm i) (abs_nonneg _)
  have hs : ‖∑ i, d.y i‖ ≤ 1+∑ i, |‖d.y i‖-1| := by
    have he : (∑ i, d.v i)+(∑ i, (d.y i-d.v i))=∑ i, d.y i := by rw [Finset.sum_sub_distrib]; ring
    have h' := norm_add_le (∑ i, d.v i) (∑ i, (d.y i-d.v i))
    rw [he] at h'
    exact h'.trans (add_le_add d.direction_sum ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hpoint i))))
  have he := critical_centroid8 d.mpos (d.a:ℂ) d.y d.w d.factor
  change d.E=((d.a:ℂ)+∑ i, d.y i)/((d.m:ℂ)+1) at he
  rw [he,norm_div]
  have hn : ‖(d.m:ℂ)+1‖ = (d.m:ℝ)+1 := by simpa using degree_norm d.m (1:ℂ)
  rw [hn]
  have hnorm := (norm_add_le (d.a:ℂ) (∑ i, d.y i)).trans (add_le_add (le_of_eq (Complex.norm_of_nonneg d.apos.le)) hs)
  calc
    _ ≤ (d.a+(1+∑ i, |‖d.y i‖-1|))/((d.m:ℝ)+1) := div_le_div_of_nonneg_right hnorm (by positivity)
    _ ≤ (d.a+(1+∑ i, |‖d.y i‖-1|))/(d.m:ℝ) :=
      div_le_div_of_nonneg_left (add_nonneg d.apos.le (add_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))) d.mRpos (by linarith)
    _ = _ := by unfold radial; ring

-- Uniform integrability is needed only for a single positive-part function.
theorem schur_tail_bound (d : Counterexample12) (R : ℝ) (hR : 1≤R) (ha : d.a≤R) :
    (∑ j, max (‖d.w j‖-R) 0)/(d.m:ℝ) ≤ d.radial := by
  let p := d.weights
  let z := allRoots8 (d.a:ℂ) d.y
  let f : Fin (d.m+1) → ℝ := fun i => max (‖z i‖-R) 0
  have hp (j : Fin d.m) : max (‖d.w j‖-R) 0 ≤ ∑ i, p.p j i*f i := by
    apply max_le
    · have h := schurWeights_row_norm8 p j
      have hh : (∑ i, p.p j i*‖z i‖)-R = ∑ i, p.p j i*(‖z i‖-R) := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.row_sum,one_mul]
      calc
        _ ≤ (∑ i, p.p j i*‖z i‖)-R := sub_le_sub_right h _
        _ = _ := hh
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (p.nonneg j i))
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.nonneg j i) (le_max_right _ _))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  rw [Finset.sum_comm] at hs
  simp only [← Finset.sum_mul,p.col_sum,Finset.mul_sum] at hs
  have hroot : (∑ i, f i) ≤ ∑ i, |‖d.y i‖-1| := by
    rw [Fin.sum_univ_succ]
    have h0 : f 0=0 := by
      change max (‖allRoots8 (d.a:ℂ) d.y 0‖-R) 0=0
      rw [allRoots8_zero,Complex.norm_of_nonneg d.apos.le]
      exact max_eq_right (sub_nonpos.mpr ha)
    rw [h0,zero_add]
    apply Finset.sum_le_sum
    intro i _
    change max (‖z i.succ‖-R) 0≤|‖d.y i‖-1|
    rw [show z i.succ=d.y i by exact allRoots8_succ _ _ _]
    exact max_le (by linarith [le_abs_self (‖d.y i‖-1)]) (abs_nonneg _)
  have hfac : (d.m:ℝ)/((d.m:ℝ)+1)≤1 := (div_le_iff₀ (by positivity : 0<(d.m:ℝ)+1)).2 (by linarith)
  have hsum0 : 0≤∑ i, f i := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  unfold radial
  apply (div_le_div_iff_of_pos_right d.mRpos).2
  have hh : (∑ i, (d.m:ℝ)/((d.m:ℝ)+1)*f i) ≤ ∑ i, f i := by
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_right hfac hsum0
  exact hs.trans (hh.trans hroot)

theorem reciprocal_centroid_bound (d : Counterexample12) (R : ℝ) (hR : 1≤R) (ha : d.a≤R) :
    ‖(d.h:ℂ)-d.E-star d.alpha‖ ≤ (1+d.h+R)*d.qloss+d.radial := by
  have hp (j : Fin d.m) : ‖(d.q j)⁻¹-star (d.q j)‖ ≤
      (1+d.h+R)*(1-‖d.q j‖)+max (‖d.w j‖-R) 0 := by
    let p := ‖d.q j‖
    let T := max (‖d.w j‖-R) 0
    have hp0 : 0<p := norm_pos_iff.mpr (d.qne j)
    have hp1 : p≤1 := (d.qlt j).le
    have hInv : p⁻¹=‖(d.h:ℂ)-d.w j‖ := by rw [← d.qinv j,norm_inv]
    have hU : p⁻¹≤d.h+R+T := by
      rw [hInv]
      have hh := norm_sub_le (d.h:ℂ) (d.w j)
      rw [Complex.norm_of_nonneg d.hpos.le] at hh
      have ht : ‖d.w j‖-R≤T := le_max_left _ _
      linarith
    have hN : 0≤p⁻¹-p := by
      have h1 : 1≤p⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hp0).2 (by simpa using hp1)
      linarith
    rw [inverse_conjugate_error12 _ (d.qne j)]
    change |p⁻¹-p|≤(1+d.h+R)*(1-p)+T
    rw [abs_of_nonneg hN]
    have he : p⁻¹-p=(1-p)*(1+p⁻¹) := by field_simp [hp0.ne']; ring
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (show 1+p⁻¹≤1+d.h+R+T by linarith) (sub_nonneg.mpr hp1)
    have h2 := mul_nonneg hp0.le (show 0≤T by exact le_max_right _ _)
    nlinarith only [h1,h2]
  have hs : (∑ j, ((d.q j)⁻¹-star (d.q j)))/(d.m:ℂ) = (d.h:ℂ)-d.E-star d.alpha := by
    simp_rw [d.qinv]
    unfold E alpha A arrayA10
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,star_div₀,star_natCast,star_sum]
    field_simp [d.mCne] <;> ring
  rw [← hs,norm_div,Complex.norm_natCast]
  have hn := (norm_sum_le Finset.univ (fun j => (d.q j)⁻¹-star (d.q j))).trans (Finset.sum_le_sum (fun j _ => hp j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hn
  calc
    _ ≤ ((1+d.h+R)*reciprocalRadialLoss12 d.q+(∑ j, max (‖d.w j‖-R) 0))/(d.m:ℝ) := div_le_div_of_nonneg_right hn d.mRpos.le
    _ = (1+d.h+R)*d.qloss+(∑ j, max (‖d.w j‖-R) 0)/(d.m:ℝ) := by unfold qloss; ring
    _ ≤ _ := add_le_add_left (d.schur_tail_bound R hR ha) _

-- A quadratic product bound at all points of the interval, once the mean
-- reciprocal has converged to the real number H.
theorem product_square_envelope (d : Counterexample12) (t : ℝ) (ht : 0≤t) :
    ‖arrayF10 d.q t‖ ≤ Real.exp (-t*d.A.re+t^2/2*d.S) := by
  have hpoint (j : Fin d.m) : ‖1-(t:ℂ)*d.q j‖ ≤
      Real.exp (-t*(d.q j).re+t^2/2*‖d.q j‖^2) := by
    let r := ‖1-(t:ℂ)*d.q j‖
    have hr : r≤Real.exp (r-1) := by linarith only [Real.add_one_le_exp (r-1)]
    have he : r^2=1-2*t*(d.q j).re+t^2*‖d.q j‖^2 := by
      dsimp [r]; simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]; ring
    apply hr.trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [he,sq_nonneg (r-1)]
  unfold arrayF10 A S arrayA10 arrayS10
  rw [norm_prod]
  apply (prod_exp_bound12 _ _ (fun _ => norm_nonneg _) hpoint).trans_eq
  congr 1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Complex.re_sum]
  try ring

end Counterexample12

set_option maxHeartbeats 2000000 in
theorem counterexample_alpha_rigid12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (hQ : Tendsto (fun n => (d n).qloss) atTop (𝓝 0)) (hR : Tendsto (fun n => (d n).radial) atTop (𝓝 0))
    (α : ℂ) (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 α)) : α=(H:ℂ) := by
  have hi := counterexample_inv_m_limit12 d hm
  have ha := counterexample_a_limit12 d H hm hh
  have hE : Tendsto (fun n => (d n).E) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ((d n).a+1)/((d n).m:ℝ)+(d n).radial) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,one_div] using ((ha.add (tendsto_const_nhds (x := (1:ℝ)))).mul hi).add hR
    exact squeeze_zero_norm' (Eventually.of_forall (fun n => (d n).root_centroid_bound)) hlim
  let R := 2*H+2
  have hR1 : 1≤R := by dsimp [R]; linarith
  have haR : ∀ᶠ n in atTop, (d n).a≤R := (ha.eventually (eventually_lt_nhds (show H<R by dsimp [R]; linarith))).mono (fun _ h => h.le)
  have hlim : Tendsto (fun n => (1+(d n).h+R)*(d n).qloss+(d n).radial) atTop (𝓝 0) := by
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add hh).add (tendsto_const_nhds (x := R))).mul hQ).add hR
  have h0 : Tendsto (fun n => ((d n).h:ℂ)-(d n).E-star (d n).alpha) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [haR] with n hn
    exact (d n).reciprocal_centroid_bound R hR1 hn
  have hhC : Tendsto (fun n => ((d n).h:ℂ)) atTop (𝓝 (H:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hstar : Tendsto (fun n => star (d n).alpha) atTop (𝓝 (star α)) := continuous_star.continuousAt.tendsto.comp hα
  have hLim := (hhC.sub hE).sub hstar
  have he : (H:ℂ)-0-star α=0 := tendsto_nhds_unique hLim h0
  have he' : star α=(H:ℂ) := by linear_combination -he
  have hs := congrArg (fun z : ℂ => star z) he'
  simpa using hs

-- Once alpha=H, this tail bound includes the right endpoint x=h.
set_option maxHeartbeats 2000000 in
theorem counterexample_zero_tail_limit12 (d : ℕ → Counterexample12) (H δ : ℝ)
    (Hpos : 0<H) (hδ : 0<δ) (hδH : δ<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 (H:ℂ))) :
    (∀ᶠ n in atTop, δ≤(d n).h) ∧
    Tendsto (fun n => (d n).k*∫ x in δ..(d n).h, ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
  let c := δ*H/8
  have hc : 0<c := by dsimp [c]; positivity
  have hT : ∀ᶠ n in atTop, δ≤(d n).h := (hh.eventually (eventually_gt_nhds hδH)).mono (fun _ hn => hn.le)
  have hαre : Tendsto (fun n => (d n).alpha.re) atTop (𝓝 H) := by simpa using Complex.continuous_re.continuousAt.tendsto.comp hα
  refine ⟨hT,?_⟩
  have hlim := (tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos (-c)).le (show Real.exp (-c)<1 by simpa using Real.exp_lt_exp.mpr (show -c<0 by linarith))).comp hm
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hT,hh.eventually (eventually_lt_nhds (show H<5*H/4 by linarith)),hαre.eventually (eventually_gt_nhds (show 3*H/4<H by linarith))] with n htn hhn han
  let z := d n
  have hpoint (t : ℝ) (ht : t ∈ Icc δ z.h) : ‖arrayF10 z.q t‖ ≤ (Real.exp (-c))^z.m := by
    have ht0 : 0≤t := hδ.le.trans ht.1
    apply (z.product_square_envelope t ht0).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hA : z.A.re=(z.m:ℝ)*z.alpha.re := by
      unfold Counterexample12.alpha
      rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
      field_simp [z.mRpos.ne']
    have htH : t≤5*H/4 := ht.2.trans hhn.le
    have haH : 3*H/4≤z.alpha.re := han.le
    have hS := mul_le_mul_of_nonneg_left z.Sbound (show 0≤t^2/2 by positivity)
    have hdiff : H/4≤2*z.alpha.re-t := by linarith
    have hp := mul_le_mul_of_nonneg_left hdiff (show 0≤t*(z.m:ℝ)/2 by positivity)
    have hδp := mul_le_mul_of_nonneg_right ht.1 (show 0≤H*(z.m:ℝ)/8 by positivity)
    dsimp [c]; rw [hA]
    nlinarith only [hS,hp,hδp]
  have hi : (∫ x in δ..z.h, ‖arrayF10 z.q x‖)≤(z.h-δ)*(Real.exp (-c))^z.m := by
    have hcst : Continuous (fun _ : ℝ => (Real.exp (-c))^z.m) := continuous_const
    have h := intervalIntegral.integral_mono_on (μ := volume) htn ((arrayF_continuous11 z.q).norm.intervalIntegrable _ _) (hcst.intervalIntegrable _ _) hpoint
    rw [intervalIntegral.integral_const,smul_eq_mul] at h; exact h
  have hN : 0≤∫ x in δ..z.h, ‖arrayF10 z.q x‖ := intervalIntegral.integral_nonneg htn (fun _ _ => norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg z.kpos.le hN)]
  have hfac : z.k*(z.h-δ)≤(z.m:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show z.h-δ≤z.h by linarith) z.kpos.le
    rwa [z.k_h] at h
  calc
    _ ≤ z.k*((z.h-δ)*(Real.exp (-c))^z.m) := mul_le_mul_of_nonneg_left hi z.kpos.le
    _ = (z.k*(z.h-δ))*(Real.exp (-c))^z.m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac (by positivity)

set_option maxHeartbeats 2000000 in
theorem counterexample_J_zero_limit12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 (H:ℂ))) :
    Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 (Real.exp (H^2)/H^2)) := by
  have hk := counterexample_k_limit12 d H Hpos hm hh
  have hhC : Tendsto (fun n => ((d n).h:ℂ)) atTop (𝓝 (H:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hA : Tendsto (fun n => (d n).A/((d n).k:ℂ)) atTop (𝓝 ((H^2:ℝ):ℂ)) := by
    simpa only [Counterexample12.A_k,Complex.ofReal_pow,Complex.ofReal_mul,pow_two] using hhC.mul hα
  have hS : ∀ᶠ n in atTop, (d n).S≤(2*H)*(d n).k := by
    filter_upwards [hh.eventually (eventually_lt_nhds (show H<2*H by linarith))] with n hn
    linarith only [(d n).Sbound,(d n).k_h,mul_le_mul_of_nonneg_left hn.le (d n).kpos.le]
  have hTail : ∀ δ : ℝ, 0<δ → δ≤H/2 →
      (∀ᶠ n in atTop, δ≤(d n).h) ∧
      Tendsto (fun n => (d n).k*∫ x in δ..(d n).h, ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
    intro δ hδ hδ'
    exact counterexample_zero_tail_limit12 d H δ Hpos hδ (by linarith) hm hh hα
  have hEndpoint := moving_endpoint_complete11 (fun n => (d n).m) (fun n => (d n).q)
    (fun n => (d n).k) (fun n => (d n).h) (2*H) (H/2) (fun n j => ((d n).qlt j).le)
    (by positivity) (by positivity) hk (Eventually.of_forall (fun n => (d n).are)) hS hTail
  have hl := hEndpoint.1 ((H^2:ℝ):ℂ) (by rw [Complex.ofReal_re]; exact sq_pos_of_pos Hpos) hA
  have hN := hl.norm
  have he : ‖Complex.exp ((H^2:ℝ):ℂ)/((H^2:ℝ):ℂ)‖=Real.exp (H^2)/H^2 := by rw [norm_div,Complex.norm_exp,Complex.ofReal_re,Complex.norm_of_nonneg (sq_nonneg H)]
  rw [he] at hN
  simpa only [Counterexample12.J,endpointJ9,sub_zero,endpointF9,arrayF10,Counterexample12.q] using hN

-- From equality in e^x/x >= e, the two nonnegative logarithmic losses tend
-- to zero, rather than merely their averages.
set_option maxHeartbeats 2000000 in
theorem counterexample_log_losses_limit12 (d : ℕ → Counterexample12)
    (hJ : Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 (Real.exp 1))) :
    (∀ᶠ n in atTop, (d n).J 0≠0) ∧
    Tendsto (fun n => (d n).D) atTop (𝓝 0) ∧ Tendsto (fun n => (d n).P) atTop (𝓝 0) := by
  have hne : ∀ᶠ n in atTop, (d n).J 0≠0 := (hJ.eventually (eventually_gt_nhds (Real.exp_pos 1))).mono (fun _ h => norm_pos_iff.mp h)
  have hR : Tendsto (fun n => (d n).r^(d n).m) atTop (𝓝 (Real.exp 1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hJ tendsto_const_nhds (fun n => (d n).Jupper) (fun n => (d n).rpow_le_exp)
  have hr : Tendsto (fun n => ‖(d n).J 0‖/((d n).r^(d n).m)) atTop (𝓝 1) := by simpa [Real.exp_ne_zero] using hJ.div hR (Real.exp_ne_zero 1)
  have hlog : Tendsto (fun n => Real.log (‖(d n).J 0‖/((d n).r^(d n).m))) atTop (𝓝 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  have hDP : Tendsto (fun n => (d n).D+(d n).P) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(Real.log (‖(d n).J 0‖/((d n).r^(d n).m)))) atTop (𝓝 0) := by simpa using hlog.neg
    apply hneg.congr'
    filter_upwards [hne] with n hn
    rw [(d n).log_exact hn]; ring
  have hD : ∀ᶠ n in atTop, 0≤(d n).D := by
    filter_upwards [hne] with n hn
    exact rootLogLoss_nonneg12 _ _ (fun i => norm_pos_iff.mpr ((d n).ynonzero_of_J hn i)) (d n).rpos
  refine ⟨hne,?_,?_⟩
  · apply squeeze_zero_norm' _ hDP
    filter_upwards [hD] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    linarith only [(d n).Ppos]
  · apply squeeze_zero_norm' _ hDP
    filter_upwards [hD] with n hn
    rw [Real.norm_eq_abs,abs_of_pos (d n).Ppos]
    linarith

namespace Counterexample12

theorem variance_bound (d : Counterexample12) : d.V ≤ d.h^2-‖d.lam‖^2 := by
  have hS := centered_norm_shift12 d.dev d.lam d.devsum
  have he (j : Fin d.m) : d.dev j+d.lam=d.x j := by unfold dev; ring
  simp_rw [he] at hS
  have hx : (∑ j, ‖d.x j‖^2)=d.h^2*d.S := by unfold x S arrayS10; simp only [norm_mul,Complex.norm_of_nonneg d.hpos.le,mul_pow,Finset.mul_sum]
  rw [hx] at hS
  have hh := mul_le_mul_of_nonneg_left d.Sbound (sq_nonneg d.h)
  unfold V
  apply (div_le_iff₀ d.mRpos).2
  unfold arrayS10
  nlinarith only [hS,hh]

theorem q_uniform (d : Counterexample12) (hP : d.P≤1/2) (j : Fin d.m) : 1/2≤‖d.q j‖ := by
  have hp : -Real.log ‖d.q j‖≤d.P := by
    unfold P reciprocalLogLoss12
    apply Finset.single_le_sum (f := fun i : Fin d.m => -Real.log ‖d.q i‖) _ (Finset.mem_univ j)
    intro i _
    linarith only [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (d.qne i)),d.qlt i]
  linarith only [hp,hP,Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (d.qne j))]

theorem root_uniform (d : Counterexample12) (hJ : d.J 0≠0) (hD : d.D≤1/10000) (hr : d.r≤101/100) (i : Fin d.m) :
    1/2≤‖d.y i‖ ∧ ‖d.y i‖≤11/10 := by
  let t := ‖d.y i‖/d.r
  let u := Real.sqrt t
  have ht : 0<t := div_pos (norm_pos_iff.mpr (d.ynonzero_of_J hJ i)) d.rpos
  have hp : t-1-Real.log t≤d.D := by
    unfold D rootLogLoss12
    apply Finset.single_le_sum (f := fun j : Fin d.m => ‖d.y j‖/d.r-1-Real.log (‖d.y j‖/d.r)) _ (Finset.mem_univ i)
    intro j _
    exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (norm_pos_iff.mpr (d.ynonzero_of_J hJ j)) d.rpos))
  have hs : (u-1)^2≤1/10000 := (rootLogLoss_scalar12 t ht).trans (hp.trans hD)
  have hu : u^2=t := Real.sq_sqrt ht.le
  have hu0 : 0≤u := Real.sqrt_nonneg _
  have huL : 99/100≤u := by
    by_contra! h
    have hh := mul_pos (show 0<99/100-u by linarith) (show 0<101/100-u by linarith)
    nlinarith only [hh,hs]
  have huU : u≤101/100 := by
    by_contra! h
    have hh := mul_pos (show 0<u-101/100 by linarith) (show 0<u-99/100 by linarith)
    nlinarith only [hh,hs]
  have htL : (99/100:ℝ)^2≤t := by rw [← hu]; gcongr
  have htU : t≤(101/100:ℝ)^2 := by rw [← hu]; gcongr
  have hrL : 1≤d.r := by unfold r; have := div_nonneg (show (0:ℝ)≤1 by norm_num) d.mRpos.le; linarith
  have he : t*d.r=‖d.y i‖ := by unfold t; field_simp [d.rpos.ne']
  have h1 := mul_le_mul htL hrL (by norm_num : (0:ℝ)≤1) ht.le
  have h2 := mul_le_mul htU hr d.rpos.le (by norm_num : (0:ℝ)≤(101/100)^2)
  constructor <;> nlinarith only [h1,h2,he]

theorem fzero_lower (d : Counterexample12) (ha : 3/4≤d.a) (hJ : 3/2≤‖d.J 0‖) :
    1≤‖(targetPolynomial (d.a:ℂ) d.y).eval 0‖ := by
  have hp : ‖d.J 0‖≤∏ i, ‖d.y i‖ := by rw [d.Jnorm]; simpa using mul_le_mul_of_nonneg_right d.Pi_le_one (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have hP : 3/2≤∏ i, ‖d.y i‖ := hJ.trans hp
  rw [target_eval_product9,zero_sub,norm_mul,norm_neg,Complex.norm_of_nonneg d.apos.le,norm_prod]
  simp only [zero_sub,norm_neg]
  have hh := mul_le_mul ha hP (by norm_num : (0:ℝ)≤3/2) d.apos.le
  linarith

end Counterexample12

-- The full stability implication along a genuinely normalized sequence.
set_option maxHeartbeats 4000000 in
theorem counterexample_rigid_sequence_impossible12 (d : ℕ → Counterexample12)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hh : Tendsto (fun n => (d n).h) atTop (𝓝 1))
    (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 1))
    (hJ : Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 (Real.exp 1))) : False := by
  obtain ⟨hJne,hD,hP⟩ := counterexample_log_losses_limit12 d hJ
  have hr := counterexample_r_limit12 d hm
  have ha := counterexample_a_limit12 d 1 hm hh
  have hhC : Tendsto (fun n => ((d n).h:ℂ)) atTop (𝓝 (1:ℂ)) := by simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hl : Tendsto (fun n => (d n).lam) atTop (𝓝 1) := by
    have he (n : ℕ) : (d n).lam=((d n).h:ℂ)*(d n).alpha := by unfold Counterexample12.lam Counterexample12.alpha; ring
    simpa only [he,mul_one] using hhC.mul hα
  have hV : Tendsto (fun n => (d n).V) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (d n).h^2-‖(d n).lam‖^2) atTop (𝓝 0) := by simpa using (hh.pow 2).sub (hl.norm.pow 2)
    apply squeeze_zero_norm' _ hlim
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤(d n).V from div_nonneg (arrayS_nonneg10 _) (d n).mRpos.le)]
    exact (d n).variance_bound
  have hcoef := centered_second_ratio_limit12 (fun n => (d n).m) (fun n => (d n).lam) hm hl
  have hcoef' : ∀ᶠ n in atTop, ‖centeredSecondRatio12 (d n).m (d n).lam-1‖≤1/32 := by
    have hh : Tendsto (fun n => ‖centeredSecondRatio12 (d n).m (d n).lam-1‖) atTop (𝓝 0) := by simpa using (hcoef.sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    exact (hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/32))).mono (fun _ h => h.le)
  have hl' : ∀ᶠ n in atTop, ‖(d n).lam-1‖≤1/240 := by
    have hh : Tendsto (fun n => ‖(d n).lam-1‖) atTop (𝓝 0) := by simpa using (hl.sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    exact (hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/240))).mono (fun _ h => h.le)
  have hmR : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have he : Tendsto (fun n => 320000*(1/2:ℝ)^((d n).m-1)*((d n).m:ℝ)) atTop (𝓝 0) := by
    have hp := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp hm
    have h := (tendsto_const_nhds (x := (640000:ℝ))).mul hp
    apply (show Tendsto (fun n => 640000*((d n).m:ℝ)*(1/2:ℝ)^((d n).m)) atTop (𝓝 0) from by simpa [mul_assoc] using h).congr'
    apply Eventually.of_forall
    intro n
    have he : (1/2:ℝ)^((d n).m)= (1/2:ℝ)^((d n).m-1)*(1/2) := by conv_lhs => rw [← Nat.sub_add_cancel (show 1≤(d n).m from (d n).mpos),pow_succ]
    dsimp only
    rw [he]; ring
  have hJn : ∀ᶠ n in atTop, 3/2≤‖(d n).J 0‖ := by
    have he := Real.add_one_le_exp (1:ℝ)
    exact (hJ.eventually (eventually_gt_nhds (show (3/2:ℝ)<Real.exp 1 by linarith))).mono (fun _ h => h.le)
  have hAll : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [hJne,hD.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/10000)),
      hP.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
      hr.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<101/100)),
      ha.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<11/10)),
      ha.eventually (eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)),
      hh.eventually (eventually_gt_nhds (by norm_num : (9/10:ℝ)<1)),
      hh.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<11/10)),
      hV.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/16)),
      hm.eventually (eventually_ge_atTop 256),
      hmR.eventually (eventually_ge_atTop (128*(Real.exp 4 * (8*(64*6*8^3+16*24*8^4)) + 2*Real.exp 2*720*64^6))),
      hmR.eventually (eventually_ge_atTop 5120000),
      he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/64)),
      hcoef',hl',hJn] with n hJ' hD' hP' hr' haU haL hhL hhU hV' hm' hsize hmL he' hc' hl'' hJn'
    let z := d n
    have hroot (i : Fin z.m) := z.root_uniform hJ' hD'.le hr'.le i
    have hroots : ∀ i, ‖allRoots8 (z.a:ℂ) z.y i‖≤11/10 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [allRoots8_zero,Complex.norm_of_nonneg z.apos.le]; exact haU.le
      · rw [allRoots8_succ]; exact (hroot j).2
    exact near_rigid_exclusion12 z hm' hhL.le hhU.le hroots (fun j => (hroot j).1) (z.q_uniform hP'.le)
      (by linarith) hl'' hV'.le (z.fzero_lower haL.le hJn') hc' hsize hmL he'.le
  exact hAll.exists.elim (fun _ h => h)

-- Main bounded-scale proof for a sequence along which the first and second
-- reciprocal means converge. This supplies all the stability hypotheses.
set_option maxHeartbeats 3000000 in
theorem bounded_scale_convergent_means_impossible12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop) (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H))
    (α β : ℂ) (hα : Tendsto (fun n => (d n).alpha) atTop (𝓝 α))
    (hβ : Tendsto (fun n => (d n).beta) atTop (𝓝 β)) : False := by
  have hlow (b : ℝ) (hb : 0<b) (hbH : b<H) := counterexample_moving_lower12 d H b Hpos hb hbH hm hh α β hα hβ
  obtain ⟨hQ,hR⟩ := counterexample_radial_limits12 d H Hpos hm hh hlow
  have hαH := counterexample_alpha_rigid12 d H Hpos hm hh hQ hR α hα
  rw [hαH] at hα
  have hJ := counterexample_J_zero_limit12 d H Hpos hm hh hα
  have hUpper : Real.exp (H^2)/H^2≤Real.exp 1 := le_of_tendsto_of_tendsto hJ tendsto_const_nhds
    (Eventually.of_forall (fun n => (d n).Jupper.trans (d n).rpow_le_exp))
  have hHsq := exp_ratio_rigid12 (H^2) (sq_pos_of_pos Hpos) hUpper
  have hH : H=1 := by
    have hp : (H-1)*(H+1)=0 := by nlinarith only [hHsq]
    rcases mul_eq_zero.mp hp with hp | hp <;> linarith
  subst H
  simp only [Complex.ofReal_one] at hα
  have hJ' : Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 (Real.exp 1)) := by simpa only [one_pow,div_one] using hJ
  exact counterexample_rigid_sequence_impossible12 d hm hh hα hJ'

/- Bounded positive scale is impossible. Only the original normalized
counterexample data and the scale/degree limits are hypotheses. -/
set_option maxHeartbeats 3000000 in
theorem bounded_scale_exclusion12 (d : ℕ → Counterexample12) (H : ℝ) (Hpos : 0<H)
    (hm : Tendsto (fun n => (d n).m) atTop atTop)
    (hh : Tendsto (fun n => (d n).h) atTop (𝓝 H)) : False := by
  have hfreq : ∃ᶠ n in atTop, (d n).alpha∈Metric.closedBall (0:ℂ) 1 :=
    (Eventually.of_forall (fun n => by simpa [Metric.mem_closedBall,dist_eq_norm] using (d n).alpha_norm)).frequently
  obtain ⟨α,_,φ,hφ,hα⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  let e := d ∘ φ
  have hfreq' : ∃ᶠ n in atTop, (e n).beta∈Metric.closedBall (0:ℂ) 1 :=
    (Eventually.of_forall (fun n => by simpa [Metric.mem_closedBall,dist_eq_norm] using (e n).beta_norm)).frequently
  obtain ⟨β,_,ψ,hψ,hβ⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq'
  let f := e ∘ ψ
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  exact bounded_scale_convergent_means_impossible12 f H Hpos
    (hm.comp hφψ) (hh.comp hφψ) α β (hα.comp hψ.tendsto_atTop) hβ

/- Interface for the previous normalization module: the Schur witness is
constructed by the already-verified Step8C, rather than assumed. -/
set_option maxHeartbeats 2000000 in
theorem bounded_scale_normalized_exclusion12
    (m : ℕ → ℕ) (a : ℕ → ℝ) (y v : ∀ n, Fin (m n) → ℂ) (H : ℝ)
    (Hpos : 0<H) (hmpos : ∀ n : ℕ, 0 < m n) (ha : ∀ n : ℕ, 0≤a n)
    (hb : ∀ n, otherBudget (y n) 0 = (m n:ℝ)+1)
    (hex : ∀ n (w : ℂ), Critical (a n:ℂ) (y n) w → 1<‖gcCentre (m n) (a n:ℂ)-w‖)
    (hv : ∀ n i, y n i≠0 → v n i=unitDirection7 (y n i))
    (hvn : ∀ n i, ‖v n i‖≤1) (hvs : ∀ n, ‖∑ i, v n i‖≤1)
    (hm : Tendsto m atTop atTop)
    (hh : Tendsto (fun n => realCentre8 (m n) (a n)) atTop (𝓝 H)) : False := by
  classical
  let w : ∀ n, Fin (m n) → ℂ := fun n => Classical.choose (malamud_pereira8C (a n:ℂ) (y n))
  have hW (n : ℕ) : CriticalFactorization (a n:ℂ) (y n) (w n) ∧ Nonempty (SchurWeights8 (allRoots8 (a n:ℂ) (y n)) (w n)) :=
    Classical.choose_spec (malamud_pereira8C (a n:ℂ) (y n))
  let S : ∀ n, SchurWeights8 (allRoots8 (a n:ℂ) (y n)) (w n) := fun n => Classical.choice (hW n).2
  have hx (n : ℕ) (j : Fin (m n)) : 1<‖(realCentre8 (m n) (a n):ℂ)-w n j‖ := by
    rw [realCentre8_cast]
    exact hex n (w n j) (critical_of_factorization _ _ _ (hW n).1 j)
  have ha' (n : ℕ) : 0<a n := by
    by_contra! hn
    have haz : a n=0 := le_antisymm hn (ha n)
    have hc : realCentre8 (m n) (a n)=0 := by rw [haz]; simp [realCentre8]
    have hB := normalized_critical_budget8 (a n) (y n) (w n) (ha n) (hb n) (S n)
    rw [hc,add_zero] at hB
    have hp (j : Fin (m n)) : 0<‖w n j‖-1 := by
      have ht := hx n j
      rw [hc,Complex.ofReal_zero,zero_sub,norm_neg] at ht
      linarith
    have hs : 0<∑ j, (‖w n j‖-1) := Finset.sum_pos (fun j _ => hp j) ⟨⟨0,hmpos n⟩,Finset.mem_univ _⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    linarith
  let d : ℕ → Counterexample12 := fun n => {
    m := m n, mpos := hmpos n, a := a n, apos := ha' n,
    y := y n, w := w n, v := v n, budget := hb n,
    factor := (hW n).1, weights := S n, excluded := hx n,
    direction := hv n, direction_norm := hvn n, direction_sum := hvs n }
  exact bounded_scale_exclusion12 d H Hpos hm hh

end
end Borcea

#print axioms Borcea.sqrt_deficit_exp12
#print axioms Borcea.prod_exp_bound12
#print axioms Borcea.segment_norm_sq12
#print axioms Borcea.segment_exp_deficit12
#print axioms Borcea.segment_product_decay12
#print axioms Borcea.reciprocal_second_budget12
#print axioms Borcea.imaginary_square_deficit12
#print axioms Borcea.shifted_root_product12
#print axioms Borcea.reciprocal_product_deficit12
#print axioms Borcea.moving_product_losses12
#print axioms Borcea.normalized_moving_losses12
#print axioms Borcea.exp_ratio_minimum12
#print axioms Borcea.exp_ratio_rigid12
#print axioms Borcea.reciprocal_phase_identity12
#print axioms Borcea.reciprocal_phase_bound12
#print axioms Borcea.rootLogLoss_nonneg12
#print axioms Borcea.reciprocalLogLoss_pos12
#print axioms Borcea.rootLogLoss_scalar12
#print axioms Borcea.log_loss_exact12
#print axioms Borcea.stability_absorption12
#print axioms Borcea.radial_abs_loss12
#print axioms Borcea.radial_sum_loss12
#print axioms Borcea.reciprocal_middle_decay12
#print axioms Borcea.reciprocal_middle_tail12
#print axioms Borcea.moving_radial_bound12
#print axioms Borcea.centered_product_exp12
#print axioms Borcea.centered_residual_bound12
#print axioms Borcea.centered_quadratic_bound12
#print axioms Borcea.exp_centered_error12
#print axioms Borcea.centered_product_error12
#print axioms Borcea.centered_factorization12
#print axioms Borcea.centered_local_error12

#print axioms Borcea.root_radial_quadratic12
#print axioms Borcea.root_radial_square_sum12
#print axioms Borcea.critical_max_norm12
#print axioms Borcea.reciprocal_phase_from_radius12
#print axioms Borcea.reciprocal_phase_quarter12
#print axioms Borcea.centered_square_shift12
#print axioms Borcea.centered_norm_shift12
#print axioms Borcea.mean_centered_sum12
#print axioms Borcea.centered_phase_sign12
#print axioms Borcea.inverse_conjugate_error12
#print axioms Borcea.inverse_radial_error12
#print axioms Borcea.reciprocal_imaginary_error12
#print axioms Borcea.small_power_absorb12
#print axioms Borcea.centroid_power_absorb12

#print axioms Borcea.centered_primitive_deriv12
#print axioms Borcea.centered_integral_formula12
#print axioms Borcea.centered_integral_one12
#print axioms Borcea.product_derivative_zero12
#print axioms Borcea.logarithmic_derivative_roots12

#print axioms Borcea.centered_base_bound12
#print axioms Borcea.centered_lam_bound12
#print axioms Borcea.centeredError_continuous12
#print axioms Borcea.centered_error_rewrite12
#print axioms Borcea.centered_error_local_envelope12
#print axioms Borcea.power_exp_envelope12
#print axioms Borcea.centered_error_local_integrated12
#print axioms Borcea.affineProduct_deriv12
#print axioms Borcea.affineProductD_deriv12
#print axioms Borcea.erase_sum_upper12
#print axioms Borcea.finite_product_exp12
#print axioms Borcea.centered_deleted_two12
#print axioms Borcea.centered_single_square12
#print axioms Borcea.centered_interp_second_bound12
#print axioms Borcea.centered_far_product_difference12
#print axioms Borcea.centered_error_far_envelope12
#print axioms Borcea.centered_error_far_integrated12
#print axioms Borcea.centered_error_full_integrated12
#print axioms Borcea.centered_integral_second_order12
#print axioms Borcea.log_norm_quadratic12
#print axioms Borcea.log_norm_small12
#print axioms Borcea.one_add_ne_zero_small12
#print axioms Borcea.centered_normalized_factor12
#print axioms Borcea.centered_log_lower12
#print axioms Borcea.sum_abs_sq12
#print axioms Borcea.root_inverse_radial12
#print axioms Borcea.root_imag_inverse12
#print axioms Borcea.centroid_imag_bound12
#print axioms Borcea.scaled_imag_bound12
#print axioms Borcea.critical_second_from_centered12
#print axioms Borcea.stability_finite_contradiction12

#print axioms Borcea.centered_second_primitive_deriv12
#print axioms Borcea.centered_second_formula12
#print axioms Borcea.centered_second_ratio_formula12
#print axioms Borcea.log_norm_linear_error12
#print axioms Borcea.relative_log_correction12
#print axioms Borcea.centeredC_lower12
#print axioms Borcea.centered_second_ratio_limit12
#print axioms Borcea.Counterexample12.mRpos
#print axioms Borcea.Counterexample12.mCne
#print axioms Borcea.Counterexample12.hpos
#print axioms Borcea.Counterexample12.kpos
#print axioms Borcea.Counterexample12.qlt
#print axioms Borcea.Counterexample12.qne
#print axioms Borcea.Counterexample12.qinv
#print axioms Borcea.Counterexample12.qlin
#print axioms Borcea.Counterexample12.wbudget
#print axioms Borcea.Counterexample12.are
#print axioms Borcea.Counterexample12.Sbound
#print axioms Borcea.Counterexample12.Ppos
#print axioms Borcea.Counterexample12.rpos
#print axioms Borcea.Counterexample12.rsum
#print axioms Borcea.Counterexample12.Jnorm
#print axioms Borcea.Counterexample12.Pi_le_one
#print axioms Borcea.Counterexample12.rpow_le_exp
#print axioms Borcea.Counterexample12.Jupper
#print axioms Borcea.Counterexample12.ynonzero_of_J
#print axioms Borcea.Counterexample12.log_exact
#print axioms Borcea.Counterexample12.mean_q
#print axioms Borcea.Counterexample12.mean_x
#print axioms Borcea.Counterexample12.devsum
#print axioms Borcea.Counterexample12.Jrescale
#print axioms Borcea.near_rigid_exclusion12
#print axioms Borcea.Counterexample12.k_h
#print axioms Borcea.Counterexample12.a_eq
#print axioms Borcea.Counterexample12.A_k
#print axioms Borcea.Counterexample12.B_k
#print axioms Borcea.Counterexample12.alpha_norm
#print axioms Borcea.Counterexample12.beta_norm
#print axioms Borcea.Counterexample12.mean_end_norm
#print axioms Borcea.Counterexample12.second_mean_lower
#print axioms Borcea.Counterexample12.imagSq_bound
#print axioms Borcea.Counterexample12.beta_real
#print axioms Borcea.Counterexample12.beta_imag
#print axioms Borcea.counterexample_inv_m_limit12
#print axioms Borcea.counterexample_r_limit12
#print axioms Borcea.counterexample_a_limit12
#print axioms Borcea.counterexample_k_limit12
#print axioms Borcea.counterexample_middle_tail_limit12
#print axioms Borcea.counterexample_moving_lower12
#print axioms Borcea.counterexample_radial_limits12
#print axioms Borcea.Counterexample12.root_direction
#print axioms Borcea.Counterexample12.root_centroid_bound
#print axioms Borcea.Counterexample12.schur_tail_bound
#print axioms Borcea.Counterexample12.reciprocal_centroid_bound
#print axioms Borcea.Counterexample12.product_square_envelope
#print axioms Borcea.counterexample_alpha_rigid12
#print axioms Borcea.counterexample_zero_tail_limit12
#print axioms Borcea.counterexample_J_zero_limit12
#print axioms Borcea.counterexample_log_losses_limit12
#print axioms Borcea.Counterexample12.variance_bound
#print axioms Borcea.Counterexample12.q_uniform
#print axioms Borcea.Counterexample12.root_uniform
#print axioms Borcea.Counterexample12.fzero_lower
#print axioms Borcea.counterexample_rigid_sequence_impossible12
#print axioms Borcea.bounded_scale_convergent_means_impossible12
#print axioms Borcea.bounded_scale_exclusion12
#print axioms Borcea.bounded_scale_normalized_exclusion12
