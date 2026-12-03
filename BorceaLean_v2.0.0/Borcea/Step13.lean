import Borcea.Step12

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace Borcea
noncomputable section
set_option maxErrors 1000
set_option maxHeartbeats 3000000

/-! Intermediate growing scales: h → ∞ and k=m/h → ∞.
We replace the manuscript's weak measure extraction by finite weighted
estimates; no additional hypotheses on the normalized counterexamples. -/

namespace Counterexample12

def weight13 (d : Counterexample12) (j : Fin d.m) : ℝ := ‖d.w j‖/d.h
def shift13 (d : Counterexample12) (j : Fin d.m) : ℂ := d.q j-1/(d.h:ℂ)
def deficit13 (d : Counterexample12) (j : Fin d.m) : ℝ := d.weight13 j+(d.shift13 j).re
def mean13 (d : Counterexample12) : ℂ := d.A/(d.k:ℂ)
def second13 (d : Counterexample12) : ℂ := d.B/(d.k:ℂ)

theorem kCne13 (d : Counterexample12) : (d.k:ℂ) ≠ 0 := by exact_mod_cast d.kpos.ne'
theorem hCne13 (d : Counterexample12) : (d.h:ℂ) ≠ 0 := by exact_mod_cast d.hpos.ne'
theorem weight_nonneg13 (d : Counterexample12) (j : Fin d.m) : 0≤d.weight13 j := by
  unfold weight13
  exact div_nonneg (norm_nonneg _) d.hpos.le

theorem weight_sum13 (d : Counterexample12) : (∑ j, d.weight13 j)≤d.k+1 := by
  unfold weight13 k endpointK9
  rw [← Finset.sum_div]
  apply (div_le_iff₀ d.hpos).2
  have he : ((d.m:ℝ)/d.h+1)*d.h=(d.m:ℝ)+d.h := by field_simp [d.hpos.ne'] <;> ring
  rw [he]; exact d.wbudget

theorem shift_eq13 (d : Counterexample12) (j : Fin d.m) :
    d.shift13 j=(d.w j/(d.h:ℂ))*d.q j := by
  unfold shift13
  have hl := d.qlin j
  calc
    d.q j-1/(d.h:ℂ) = ((d.h:ℂ)*d.q j-1)/(d.h:ℂ) := by field_simp [d.hCne13] <;> ring
    _ = (d.w j/(d.h:ℂ))*d.q j := by rw [hl] <;> ring

theorem shift_norm13 (d : Counterexample12) (j : Fin d.m) :
    ‖d.shift13 j‖=d.weight13 j*‖d.q j‖ := by
  rw [d.shift_eq13,norm_mul,norm_div,Complex.norm_of_nonneg d.hpos.le] <;> rfl

theorem shift_le13 (d : Counterexample12) (j : Fin d.m) : ‖d.shift13 j‖≤d.weight13 j := by
  rw [d.shift_norm13]
  simpa using mul_le_mul_of_nonneg_left (d.qlt j).le (d.weight_nonneg13 j)

theorem deficit_nonneg13 (d : Counterexample12) (j : Fin d.m) : 0≤d.deficit13 j := by
  unfold deficit13
  have hr := Complex.abs_re_le_norm (d.shift13 j)
  have h := (neg_le_abs (d.shift13 j).re).trans (hr.trans (d.shift_le13 j))
  linarith only [h]

theorem shift_sum13 (d : Counterexample12) : (∑ j, d.shift13 j)=d.A-(d.k:ℂ) := by
  unfold shift13 A arrayA10 k endpointK9
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem deficit_sum13 (d : Counterexample12) :
    (∑ j, d.deficit13 j) ≤ 1+d.A.re := by
  unfold deficit13
  rw [Finset.sum_add_distrib,← Complex.re_sum,d.shift_sum13,Complex.sub_re,Complex.ofReal_re]
  linarith only [d.weight_sum13]

theorem mean_disk13 (d : Counterexample12) : ‖d.mean13-1‖≤1+1/d.k := by
  have hs : ‖∑ j, d.shift13 j‖≤d.k+1 :=
    (norm_sum_le Finset.univ d.shift13).trans ((Finset.sum_le_sum (fun j _ => d.shift_le13 j)).trans d.weight_sum13)
  have he : d.mean13-1=(∑ j, d.shift13 j)/(d.k:ℂ) := by
    rw [d.shift_sum13]; unfold mean13; field_simp [d.kCne13] <;> ring
  rw [he,norm_div,Complex.norm_of_nonneg d.kpos.le]
  apply (div_le_iff₀ d.kpos).2
  have h : (1+1/d.k)*d.k=d.k+1 := by field_simp [d.kpos.ne'] <;> ring
  rwa [h]

theorem mean_bound13 (d : Counterexample12) (hk : 1≤d.k) : ‖d.mean13‖≤3 := by
  have h := d.mean_disk13
  have hi : 1/d.k≤1 := (div_le_iff₀ d.kpos).2 (by linarith)
  have ht : ‖d.mean13‖≤‖d.mean13-1‖+1 := by
    calc
      ‖d.mean13‖ = ‖(d.mean13-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ _ := by simpa using norm_add_le (d.mean13-1) (1:ℂ)
  linarith

theorem q_norm_sum13 (d : Counterexample12) : (∑ j, ‖d.q j‖) ≤ 2*d.k+1 := by
  have hp (j : Fin d.m) : ‖d.q j‖≤1/d.h+d.weight13 j := by
    have he : d.q j=(1/(d.h:ℂ))+d.shift13 j := by unfold shift13; ring
    have hh := norm_add_le (1/(d.h:ℂ)) (d.shift13 j)
    rw [← he,norm_div,norm_one,Complex.norm_of_nonneg d.hpos.le] at hh
    exact hh.trans (add_le_add_left (d.shift_le13 j) _)
  have hs := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hp j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (d.m:ℝ)*(1/d.h)=d.k := by unfold k endpointK9; ring
  rw [he] at hs
  linarith only [hs,d.weight_sum13]

theorem second_budget13 (d : Counterexample12) (hk : 1≤d.k) : d.S≤3*d.k := by
  have hs : d.S≤∑ j, ‖d.q j‖ := by
    unfold S arrayS10
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (d.qlt j).le (norm_nonneg (d.q j))
    simpa [pow_two] using h
  linarith only [hs,d.q_norm_sum13,hk]

-- Small weight forces a small reciprocal. This is the bulk of the array.
theorem small_weight_q13 (d : Counterexample12) (j : Fin d.m)
    (hp : d.weight13 j≤1/2) : ‖d.q j‖≤2/d.h := by
  have he : d.q j=(1/(d.h:ℂ))+d.shift13 j := by unfold shift13; ring
  have ht := norm_add_le (1/(d.h:ℂ)) (d.shift13 j)
  rw [← he,norm_div,norm_one,Complex.norm_of_nonneg d.hpos.le,d.shift_norm13] at ht
  have hx := mul_le_mul_of_nonneg_right hp (norm_nonneg (d.q j))
  rw [show 2/d.h=2*(1/d.h) by ring]
  linarith only [ht,hx]

-- Large reciprocal forces weight close to one.
theorem large_q_weight13 (d : Counterexample12) (j : Fin d.m) (ε : ℝ)
    (he : 0<ε) (hq : ε≤‖d.q j‖) : 1-1/(d.h*ε)≤d.weight13 j := by
  have h := norm_add_le (d.w j*d.q j) (1:ℂ)
  have heq : d.w j*d.q j+1=(d.h:ℂ)*d.q j := by rw [d.qlin j] <;> ring
  rw [heq] at h
  rw [norm_mul,Complex.norm_of_nonneg d.hpos.le,norm_mul,norm_one] at h
  have hp : d.h*d.weight13 j=‖d.w j‖ := by unfold weight13; field_simp [d.hpos.ne']
  by_contra! hb
  have ht : 1-d.weight13 j>1/(d.h*ε) := by linarith
  have hpos : 0<1-d.weight13 j := lt_trans (div_pos (by norm_num) (mul_pos d.hpos he)) ht
  have hmul := mul_lt_mul_of_pos_right ht (mul_pos d.hpos he)
  have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg d.hpos.le hpos.le)
  have heq : 1/(d.h*ε)*(d.h*ε)=1 := by field_simp [d.hpos.ne',he.ne']
  rw [heq] at hmul
  rw [← hp] at h
  nlinarith only [hmul,hq',h]

-- Quantitative equality case in the disk constraint. The error is linear
-- in the deficit, up to an arbitrarily small multiple of the total weight.
theorem shift_quadratic_deficit13 (d : Counterexample12) (j : Fin d.m)
    (hh : 1≤d.h) :
    ‖d.shift13 j‖*‖d.q j+1‖^2≤4*d.deficit13 j+4*d.weight13 j/d.h := by
  let r := d.shift13 j
  let q := d.q j
  let p := d.weight13 j
  have hp := d.weight_nonneg13 j
  have hrp : ‖r‖≤p := d.shift_le13 j
  have hrq : ‖r‖=p*‖q‖ := d.shift_norm13 j
  have hq : ‖q‖≤1 := (d.qlt j).le
  have hi : 0≤1/d.h := div_nonneg (by norm_num) d.hpos.le
  have hi' : 1/d.h≤1 := (div_le_iff₀ d.hpos).2 (by linarith)
  have he : q=r+1/(d.h:ℂ) := by dsimp [q,r,shift13]; ring
  have hnorm : ‖q‖≤‖r‖+1/d.h := by
    have h := norm_add_le r (1/(d.h:ℂ))
    rw [← he,norm_div,norm_one,Complex.norm_of_nonneg d.hpos.le] at h; exact h
  have hr2 : ‖r‖≤2 := by
    have h := norm_sub_le q (1/(d.h:ℂ))
    rw [norm_div,norm_one,Complex.norm_of_nonneg d.hpos.le] at h
    change ‖r‖≤_ at h
    linarith only [h,hq,hi']
  have hre : q.re=r.re+1/d.h := by rw [he,Complex.add_re,← Complex.ofReal_one,Complex.div_ofReal_re,Complex.ofReal_re]
  have hsq : ‖q+1‖^2≤2*(1+q.re) := by
    have h : ‖q‖^2≤1 := by nlinarith only [mul_le_mul hq hq (norm_nonneg q) (by norm_num : (0:ℝ)≤1)]
    have heq : ‖q+1‖^2=‖q‖^2+2*q.re+1 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]; ring
    linarith only [h,heq]
  have h1 : ‖r‖*(1-‖q‖)≤p-‖r‖ := by
    calc
      _ ≤ p*(1-‖q‖) := mul_le_mul_of_nonneg_right hrp (sub_nonneg.mpr hq)
      _ = _ := by rw [hrq]; ring
  have h2 : ‖r‖*(‖q‖-‖r‖)≤p/d.h := by
    have hx := mul_le_mul_of_nonneg_left (show ‖q‖-‖r‖≤1/d.h by linarith) (norm_nonneg r)
    have hy := mul_le_mul_of_nonneg_right hrp hi
    calc
      _ ≤ ‖r‖*(1/d.h) := hx
      _ ≤ p*(1/d.h) := hy
      _ = _ := by ring
  have h3 : ‖r‖*(‖r‖+r.re)≤2*(‖r‖+r.re) := by
    apply mul_le_mul_of_nonneg_right hr2
    linarith only [(neg_le_abs r.re).trans (Complex.abs_re_le_norm r)]
  have h4 : ‖r‖*(1/d.h)≤p/d.h := by simpa [div_eq_mul_inv,one_div] using mul_le_mul_of_nonneg_right hrp hi
  have h5 := mul_le_mul_of_nonneg_left hsq (norm_nonneg r)
  change ‖r‖*‖q+1‖^2≤4*(p+r.re)+4*p/d.h
  rw [hre] at h5
  calc
    _ ≤ ‖r‖*(2*(1+(r.re+1/d.h))) := h5
    _ = 2*((‖r‖*(1-‖q‖)+‖r‖*(‖q‖-‖r‖))+
        (‖r‖*(‖r‖+r.re)+‖r‖*(1/d.h))) := by ring
    _ ≤ 2*((p-‖r‖+p/d.h)+(2*(‖r‖+r.re)+p/d.h)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) (by norm_num)
    _ ≤ _ := by
      rw [show 4*p/d.h=4*(p/d.h) by ring]
      linarith only [hrp]

theorem second_error13 (d : Counterexample12) (hh : 1≤d.h) (ε : ℝ) (he : 0<ε) :
    ‖d.second13-1-(1/(d.h:ℂ)-1)*d.mean13‖ ≤
      ε*(1+1/d.k)+((1/d.k+d.mean13.re)+(1+1/d.k)/d.h)/ε := by
  let E : ℂ := ∑ j, d.shift13 j*(d.q j+1)
  have heq : E=d.B-(d.k:ℂ)-(1/(d.h:ℂ)-1)*d.A := by
    have hp (j : Fin d.m) : d.shift13 j*(d.q j+1)=(d.q j)^2+d.shift13 j-(1/(d.h:ℂ))*d.q j := by unfold shift13; ring
    simp only [E,hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,d.shift_sum13]
    change d.B+(d.A-(d.k:ℂ))-(1/(d.h:ℂ))*d.A=_
    ring
  have hp (j : Fin d.m) : ‖d.shift13 j*(d.q j+1)‖ ≤ ε*d.weight13 j+(d.deficit13 j+d.weight13 j/d.h)/ε := by
    rw [norm_mul]
    have h := d.shift_quadratic_deficit13 j hh
    have hs := mul_nonneg (norm_nonneg (d.shift13 j)) (sq_nonneg (‖d.q j+1‖-2*ε))
    have ht := mul_le_mul_of_nonneg_right (d.shift_le13 j) (sq_nonneg ε)
    have hdiv : (ε*d.weight13 j+(d.deficit13 j+d.weight13 j/d.h)/ε)*ε = ε^2*d.weight13 j+d.deficit13 j+d.weight13 j/d.h := by field_simp [he.ne'] <;> ring
    by_contra! hbad
    have hhbad := mul_lt_mul_of_pos_right hbad he
    rw [hdiv] at hhbad
    have hupper : 4*(‖d.shift13 j‖*‖d.q j+1‖*ε) ≤
        4*(ε^2*d.weight13 j+d.deficit13 j+d.weight13 j/d.h) := by
      calc
        _ = ‖d.shift13 j‖*‖d.q j+1‖^2+4*(‖d.shift13 j‖*ε^2)-
            ‖d.shift13 j‖*(‖d.q j+1‖-2*ε)^2 := by ring
        _ ≤ ‖d.shift13 j‖*‖d.q j+1‖^2+4*(‖d.shift13 j‖*ε^2) := sub_le_self _ hs
        _ ≤ (4*d.deficit13 j+4*d.weight13 j/d.h)+4*(d.weight13 j*ε^2) :=
          add_le_add h (mul_le_mul_of_nonneg_left ht (by norm_num))
        _ = _ := by ring
    exact (not_lt_of_ge hupper) (mul_lt_mul_of_pos_left hhbad (by norm_num))
  have hs := (norm_sum_le Finset.univ (fun j => d.shift13 j*(d.q j+1))).trans (Finset.sum_le_sum (fun j _ => hp j))
  change ‖E‖≤_ at hs
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hs
  have hW := d.weight_sum13
  have hD := d.deficit_sum13
  have hW' := div_le_div_of_nonneg_right hW d.hpos.le
  have hs' : ‖E‖≤ε*(d.k+1)+(1+d.A.re+(d.k+1)/d.h)/ε := by
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hW he.le) (div_le_div_of_nonneg_right (add_le_add hD hW') he.le))
  have hE : d.second13-1-(1/(d.h:ℂ)-1)*d.mean13=E/(d.k:ℂ) := by
    rw [heq]; unfold second13 mean13; field_simp [d.kCne13] <;> ring
  rw [hE,norm_div,Complex.norm_of_nonneg d.kpos.le]
  have hA : d.mean13.re=d.A.re/d.k := by unfold mean13; rw [Complex.div_ofReal_re]
  apply (div_le_iff₀ d.kpos).2
  have hr : (ε*(1+1/d.k)+((1/d.k+d.mean13.re)+(1+1/d.k)/d.h)/ε)*d.k = ε*(d.k+1)+(1+d.A.re+(d.k+1)/d.h)/ε := by
    rw [hA]
    field_simp [d.kpos.ne',d.hpos.ne',he.ne'] <;> ring
  rw [hr]; exact hs' 

end Counterexample12

-- The tangent-line bound for the logarithm gives a uniform gap for x≥δ.
theorem log_one_add_linear13 (δ x : ℝ) (hδ : 0<δ) (hx : δ≤x) :
    Real.log (1+x)≤(Real.log (1+δ)/δ)*x := by
  have ha : 0<1+δ := by linarith
  have hb : 0<1+x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h2
  have h3 : δ/(1+δ)≤Real.log (1+δ) := by
    have he : δ/(1+δ)=1-(1+δ)⁻¹ := by field_simp [ha.ne'] <;> ring
    linarith only [he,h2]
  have h4 : 1/(1+δ)≤Real.log (1+δ)/δ := by
    apply (le_div_iff₀ hδ).2
    convert h3 using 1 <;> ring
  have he : (1+x)/(1+δ)-1=(x-δ)/(1+δ) := by field_simp [ha.ne'] <;> ring
  rw [he] at h1
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hx)
  have h6 : (Real.log (1+δ)/δ)*δ=Real.log (1+δ) := by field_simp [hδ.ne']
  calc
    Real.log (1+x) ≤ Real.log (1+δ)+(x-δ)/(1+δ) := by linarith only [h1]
    _ = Real.log (1+δ)+(x-δ)*(1/(1+δ)) := by ring
    _ ≤ Real.log (1+δ)+(x-δ)*(Real.log (1+δ)/δ) := add_le_add_left h5 _
    _ = (Real.log (1+δ)/δ)*δ+(x-δ)*(Real.log (1+δ)/δ) :=
      congrArg (fun t : ℝ => t+(x-δ)*(Real.log (1+δ)/δ)) h6.symm
    _ = _ := by ring

theorem log_one_add_slope13 (δ : ℝ) (hδ : 0<δ) :
    0≤Real.log (1+δ)/δ ∧ Real.log (1+δ)/δ<1 := by
  constructor
  · exact div_nonneg (Real.log_nonneg (by linarith)) hδ.le
  · apply (div_lt_iff₀ hδ).2
    have h := Real.log_lt_sub_one_of_pos (show 0<1+δ by linarith) (show 1+δ≠1 by linarith)
    linarith

namespace Counterexample12

-- A single envelope, valid throughout δ≤x≤h, replaces the manuscript's
-- separate estimates on [δ,h/4] and [h/4,h].
theorem factor_tail13 (d : Counterexample12) (j : Fin d.m) (δ x s : ℝ)
    (hδ : 0<δ) (hx : δ≤x) (hxh : x≤d.h)
    (hs : 0<s) (hs8 : s≤1/8) (hγ : Real.log (1+δ)/δ≤1-4*s)
    (hh : 8/s≤d.h) :
    ‖1-(x:ℂ)*d.q j‖≤Real.exp (-x/d.h+(1-2*s)*x*d.weight13 j) := by
  let p := d.weight13 j
  have hp : 0≤p := d.weight_nonneg13 j
  have hx0 : 0≤x := hδ.le.trans hx
  have hhs : 8≤d.h*s := (div_le_iff₀ hs).1 hh
  have hh8 : 8≤d.h := by
    have h := mul_le_mul_of_nonneg_left (show s≤1 by linarith) d.hpos.le
    linarith only [h,hhs]
  have hinv : 1/d.h≤s := (div_le_iff₀ d.hpos).2 (by linarith only [hhs])
  have hinv8 : 1/d.h≤1/8 := (div_le_iff₀ d.hpos).2 (by linarith only [hh8])
  have ht : ‖1-(x:ℂ)*d.q j‖≤1+x*‖d.q j‖ := by
    simpa only [norm_one,norm_neg,norm_mul,Complex.norm_of_nonneg hx0] using norm_sub_le (1:ℂ) ((x:ℂ)*d.q j)
  by_cases hsmall : p≤1/2
  · have hq := d.small_weight_q13 j hsmall
    have hr : ‖d.shift13 j‖≤p*(2/d.h) := by rw [d.shift_norm13]; exact mul_le_mul_of_nonneg_left hq hp
    have hb : 0≤1-x/d.h := by have h := (div_le_iff₀ d.hpos).2 (by simpa using hxh : x≤1*d.h); linarith
    have he : 1-(x:ℂ)*d.q j=((1-x/d.h:ℝ):ℂ)-(x:ℂ)*d.shift13 j := by
      unfold shift13; push_cast; ring
    have ht' := norm_sub_le (((1-x/d.h:ℝ):ℂ)) ((x:ℂ)*d.shift13 j)
    rw [← he,Complex.norm_of_nonneg hb,norm_mul,Complex.norm_of_nonneg hx0] at ht'
    have hc : 2/d.h≤1-2*s := by
      have h := mul_le_mul_of_nonneg_left hinv8 (by norm_num : (0:ℝ)≤2)
      linarith only [h,hs8,show 2*(1/d.h)=2/d.h by ring]
    have hE : 1-x/d.h+x*‖d.shift13 j‖≤1+(-x/d.h+(1-2*s)*x*p) := by
      have h := hr.trans (mul_le_mul_of_nonneg_left hc hp)
      calc
        _ ≤ 1-x/d.h+x*(p*(1-2*s)) := add_le_add_left (mul_le_mul_of_nonneg_left h hx0) _
        _ = _ := by ring
    apply ht'.trans (hE.trans _)
    linarith only [Real.add_one_le_exp (-x/d.h+(1-2*s)*x*p)]
  · have hp2 : 1/2<p := lt_of_not_ge hsmall
    by_cases hq : ‖d.q j‖≤1/8
    · have hc : 1/8+1/d.h≤(1-2*s)*p := by
        have hh := mul_le_mul_of_nonneg_left hp2.le (show 0≤1-2*s by linarith)
        nlinarith only [hh,hinv8,hs8]
      have hE : x*‖d.q j‖≤ -x/d.h+(1-2*s)*x*p := by
        have h := mul_le_mul_of_nonneg_left (add_le_add_right hq (1/d.h)) hx0
        have h' := mul_le_mul_of_nonneg_left hc hx0
        calc
          _ = x*(‖d.q j‖+1/d.h)-x*(1/d.h) := by ring
          _ ≤ x*((1-2*s)*p)-x*(1/d.h) := sub_le_sub_right (h.trans h') _
          _ = _ := by ring
      apply ht.trans
      calc
        _ ≤ Real.exp (x*‖d.q j‖) := by linarith only [Real.add_one_le_exp (x*‖d.q j‖)]
        _ ≤ _ := Real.exp_le_exp.mpr hE
    · have hp' : 1-s≤p := by
        have h := d.large_q_weight13 j (1/8) (by norm_num) (le_of_lt (lt_of_not_ge hq))
        have hi : 1/(d.h*(1/8))≤s := (div_le_iff₀ (mul_pos d.hpos (by norm_num : (0:ℝ)<1/8))).2 (by nlinarith only [hhs])
        linarith only [h,hi]
      have hc : Real.log (1+δ)/δ+1/d.h≤(1-2*s)*p := by
        have h := mul_le_mul_of_nonneg_left hp' (show 0≤1-2*s by linarith)
        nlinarith only [h,hγ,hinv,sq_nonneg s]
      have hE : Real.log (1+x)≤ -x/d.h+(1-2*s)*x*p := by
        have h := log_one_add_linear13 δ x hδ hx
        have h' := mul_le_mul_of_nonneg_left hc hx0
        calc
          _ ≤ (Real.log (1+δ)/δ)*x := h
          _ = x*(Real.log (1+δ)/δ+1/d.h)-x*(1/d.h) := by ring
          _ ≤ x*((1-2*s)*p)-x*(1/d.h) := sub_le_sub_right h' _
          _ = _ := by ring
      calc
        _ ≤ 1+x*‖d.q j‖ := ht
        _ ≤ 1+x := by nlinarith only [mul_le_mul_of_nonneg_left (d.qlt j).le hx0]
        _ = Real.exp (Real.log (1+x)) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hE

theorem product_tail13 (d : Counterexample12) (δ x s : ℝ)
    (hδ : 0<δ) (hx : δ≤x) (hxh : x≤d.h)
    (hs : 0<s) (hs8 : s≤1/8) (hγ : Real.log (1+δ)/δ≤1-4*s)
    (hh : 8/s≤d.h) (hk : 1/s≤d.k) :
    ‖arrayF10 d.q x‖≤Real.exp (-s*d.k*x) := by
  have h := prod_exp_bound12 (fun j => ‖1-(x:ℂ)*d.q j‖)
    (fun j => -x/d.h+(1-2*s)*x*d.weight13 j) (fun j => norm_nonneg _)
    (fun j => d.factor_tail13 j δ x s hδ hx hxh hs hs8 hγ hh)
  unfold arrayF10
  rw [norm_prod]
  apply h.trans
  apply Real.exp_le_exp.mpr
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  have hx0 : 0≤x := hδ.le.trans hx
  have hW := mul_le_mul_of_nonneg_left d.weight_sum13 (mul_nonneg (show 0≤1-2*s by linarith) hx0)
  have hk' : 1≤d.k*s := (div_le_iff₀ hs).1 hk
  have hc : (1-2*s)*(d.k+1)≤(1-s)*d.k := by nlinarith only [hk',hs]
  have hc' := mul_le_mul_of_nonneg_right hc hx0
  have he : (d.m:ℝ)*(-x/d.h) = -d.k*x := by unfold k endpointK9; ring
  rw [he]
  nlinarith only [hW,hc']

-- The reciprocal product is exponentially small without taking logarithms.
theorem pi_small13 (d : Counterexample12) (hh : 8≤d.h) (hk : 1≤d.k) :
    endpointPi9 d.h d.w≤Real.exp (-(d.m:ℝ)/4) := by
  have hp (j : Fin d.m) : ‖d.q j‖≤Real.exp (-1/2+d.weight13 j) := by
    by_cases h : d.weight13 j≤1/2
    · have hq := d.small_weight_q13 j h
      have h2 : 2/d.h≤1/2 := (div_le_iff₀ d.hpos).2 (by linarith)
      have he : 1/2≤Real.exp (-1/2+d.weight13 j) := by
        have ht := Real.add_one_le_exp (-1/2+d.weight13 j)
        linarith only [ht,d.weight_nonneg13 j]
      exact hq.trans (h2.trans he)
    · have he : 1≤Real.exp (-1/2+d.weight13 j) := by
        calc
          (1:ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [lt_of_not_ge h])
      exact (d.qlt j).le.trans he
  change (∏ j, ‖d.q j‖)≤_
  apply (prod_exp_bound12 (fun j => ‖d.q j‖) (fun j => -1/2+d.weight13 j) (fun j => norm_nonneg _) hp).trans
  apply Real.exp_le_exp.mpr
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : 8*d.k≤(d.m:ℝ) := by rw [← d.k_h]; nlinarith only [mul_le_mul_of_nonneg_left hh d.kpos.le]
  linarith only [d.weight_sum13,hm,hk]

end Counterexample12

-- The integral of the uniform envelope. No moving upper endpoint issue.
theorem intermediate_tail_integral13 (d : Counterexample12) (δ s : ℝ)
    (hδ : 0<δ) (hδh : δ≤d.h) (hs : 0<s) (hs8 : s≤1/8)
    (hγ : Real.log (1+δ)/δ≤1-4*s) (hh : 8/s≤d.h) (hk : 1/s≤d.k) :
    d.k*(∫ x in δ..d.h, ‖arrayF10 d.q x‖)≤Real.exp (-s*d.k*δ)/s := by
  let c := s*d.k
  have hc : 0<c := mul_pos hs d.kpos
  have hpoint (x : ℝ) (hx : x∈Icc δ d.h) : ‖arrayF10 d.q x‖≤Real.exp (-c*x) :=
    by
      simpa only [c, neg_mul] using d.product_tail13 δ x s hδ hx.1 hx.2 hs hs8 hγ hh hk
  have hcont : Continuous (fun x : ℝ => Real.exp (-c*x)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hδh
    ((arrayF_continuous11 d.q).norm.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hpoint
  have hprim (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-c*u)/(-c)) (Real.exp (-c*t)) t := by
    have ht := (((hasDerivAt_id t).const_mul (-c)).exp).div_const (-c)
    convert ht using 1 <;> (simp [hc.ne'] <;> ring)
  have hI : (∫ t in δ..d.h, Real.exp (-c*t)) = (Real.exp (-c*d.h)-Real.exp (-c*δ))/(-c) := by
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := δ) (b := d.h)
      (fun t _ => hprim t) (hcont.intervalIntegrable _ _)
    rw [ht] <;> ring
  have hI' : (∫ t in δ..d.h, Real.exp (-c*t))≤Real.exp (-c*δ)/c := by
    rw [hI,show (Real.exp (-c*d.h)-Real.exp (-c*δ))/(-c)=(Real.exp (-c*δ)-Real.exp (-c*d.h))/c by ring]
    apply (div_le_div_iff_of_pos_right hc).2
    linarith only [Real.exp_pos (-c*d.h)]
  calc
    _ ≤ d.k*(∫ t in δ..d.h, Real.exp (-c*t)) := mul_le_mul_of_nonneg_left hi d.kpos.le
    _ ≤ d.k*(Real.exp (-c*δ)/c) := mul_le_mul_of_nonneg_left hI' d.kpos.le
    _ = _ := by dsimp [c]; field_simp [hs.ne',d.kpos.ne'] <;> ring

-- An elementary bound replaces any need for an API for exp at -infinity.
theorem intermediate_exp_inv13 (c x : ℝ) (hc : 0<c) (hx : 0<x) :
    Real.exp (-c*x)≤(1/c)*(1/x) := by
  have h := power_exp_envelope12 1 c x hc hx.le
  norm_num [Nat.factorial] at h
  have h' : x*Real.exp (-c*x)≤1/c := by simpa using h
  have he : (1/c)*(1/x)*x=1/c := by field_simp [hx.ne']
  by_contra! hb
  have hh := mul_lt_mul_of_pos_right hb hx
  rw [he] at hh
  nlinarith only [hh,h']

theorem intermediate_tail_limit13 (d : ℕ → Counterexample12) (δ : ℝ) (hδ : 0<δ)
    (hh : Tendsto (fun n => (d n).h) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop atTop) :
    (∀ᶠ n in atTop, δ≤(d n).h) ∧
    Tendsto (fun n => (d n).k*∫ x in δ..(d n).h, ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
  let γ := Real.log (1+δ)/δ
  let s := (1-γ)/8
  obtain ⟨hγ0,hγ1⟩ := log_one_add_slope13 δ hδ
  have hs : 0<s := by dsimp [s,γ]; linarith
  have hs8 : s≤1/8 := by dsimp [s,γ]; linarith
  have hγ : γ≤1-4*s := by dsimp [s]; linarith
  have hδh := hh.eventually (eventually_ge_atTop δ)
  refine ⟨hδh,?_⟩
  have hi : Tendsto (fun n => 1/(d n).k) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero.comp hk
  have hu : Tendsto (fun n => (1/(s*δ)/s)*(1/(d n).k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1/(s*δ)/s)).mul hi
  apply squeeze_zero_norm' _ hu
  filter_upwards [hδh,hh.eventually (eventually_ge_atTop (8/s)),hk.eventually (eventually_ge_atTop (1/s))] with n hn hn' hn''
  let z := d n
  have hN : 0≤z.k*(∫ x in δ..z.h, ‖arrayF10 z.q x‖) :=
    mul_nonneg z.kpos.le (intervalIntegral.integral_nonneg hn (fun _ _ => norm_nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg hN]
  calc
    _ ≤ Real.exp (-s*z.k*δ)/s := intermediate_tail_integral13 z δ s hδ hn hs hs8 hγ hn' hn''
    _ ≤ ((1/(s*δ))*(1/z.k))/s := by
      apply div_le_div_of_nonneg_right _ hs.le
      have h := intermediate_exp_inv13 (s*δ) z.k (mul_pos hs hδ) z.kpos
      convert h using 1 <;> ring_nf
    _ = _ := by ring

theorem intermediate_J_limit13 (d : ℕ → Counterexample12)
    (hh : Tendsto (fun n => (d n).h) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop atTop) :
    Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => ((d n).m:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hh.eventually (eventually_ge_atTop 1),hk.eventually (eventually_ge_atTop (max M 1))] with n hn hn'
    have h := mul_le_mul_of_nonneg_left hn (d n).kpos.le
    rw [(d n).k_h,mul_one] at h
    exact (le_max_left M 1).trans (hn'.trans h)
  have hi : Tendsto (fun n => 1/((d n).m:ℝ)) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero.comp hm
  have hu : Tendsto (fun n => (4*Real.exp 1)*(1/((d n).m:ℝ))) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := 4*Real.exp 1)).mul hi
  apply squeeze_zero_norm' _ hu
  filter_upwards [hh.eventually (eventually_ge_atTop 8),hk.eventually (eventually_ge_atTop 1)] with n hn hn'
  let z := d n
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),z.Jnorm]
  have hP := z.pi_small13 hn hn'
  have hR : (∏ i, ‖z.y i‖)≤Real.exp 1 := by
    have h := normalized_root_prod_exp9 z.mpos z.y z.budget
    exact h
  calc
    _ ≤ Real.exp (-(z.m:ℝ)/4)*Real.exp 1 := mul_le_mul hP hR (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (Real.exp_nonneg _)
    _ ≤ ((1/(1/4:ℝ))*(1/(z.m:ℝ)))*Real.exp 1 := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have h := intermediate_exp_inv13 (1/4) (z.m:ℝ) (by norm_num) z.mRpos
      convert h using 1 <;> ring_nf
    _ = _ := by ring

-- A limit of the first moment lies in the disk centred at 1 of radius 1.
-- If its real part is zero, it vanishes, and the second moment is 1.
theorem intermediate_moment_limits13 (d : ℕ → Counterexample12) (l b : ℂ)
    (hh : Tendsto (fun n => (d n).h) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop atTop)
    (hl : Tendsto (fun n => (d n).mean13) atTop (𝓝 l))
    (hb : Tendsto (fun n => (d n).second13) atTop (𝓝 b)) :
    0<l.re ∨ (l=0 ∧ b=1) := by
  have hi : Tendsto (fun n => 1/(d n).k) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero.comp hk
  have hj : Tendsto (fun n => 1/(d n).h) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero.comp hh
  have hdisk : ‖l-1‖≤1 := by
    have hL := (hl.sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    have hU : Tendsto (fun n => 1+1/(d n).k) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
    exact le_of_tendsto_of_tendsto hL hU (Eventually.of_forall (fun n => (d n).mean_disk13))
  by_cases hpos : 0<l.re
  · exact Or.inl hpos
  have hl0 : l=0 := by
    have hs := mul_le_mul hdisk hdisk (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    have he : ‖l-1‖^2=‖l‖^2-2*l.re+1 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]; ring
    have hnorm : ‖l‖=0 := by nlinarith only [hs,he,le_of_not_gt hpos,norm_nonneg l,sq_nonneg ‖l‖]
    exact norm_eq_zero.mp hnorm
  refine Or.inr ⟨hl0,?_⟩
  have hlz : Tendsto (fun n => (d n).mean13) atTop (𝓝 0) := by simpa [hl0] using hl
  have hlre : Tendsto (fun n => (d n).mean13.re) atTop (𝓝 0) := by simpa using Complex.continuous_re.continuousAt.tendsto.comp hlz
  have hjC : Tendsto (fun n => 1/((d n).h:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Complex.ofReal_div] using Complex.continuous_ofReal.continuousAt.tendsto.comp hj
  have hL : Tendsto (fun n => ‖(d n).second13-1-(1/((d n).h:ℂ)-1)*(d n).mean13‖) atTop (𝓝 ‖b-1‖) := by
    simpa using ((hb.sub (tendsto_const_nhds (x := (1:ℂ)))).sub ((hjC.sub (tendsto_const_nhds (x := (1:ℂ)))).mul hlz)).norm
  have hBound (ε : ℝ) (he : 0<ε) : ‖b-1‖≤ε := by
    have h1 : Tendsto (fun n => 1+1/(d n).k) atTop (𝓝 (1:ℝ)) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
    have h2 : Tendsto (fun n => (1+1/(d n).k)/(d n).h) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,one_div] using h1.mul hj
    have hu : Tendsto (fun n => ε*(1+1/(d n).k)+((1/(d n).k+(d n).mean13.re)+(1+1/(d n).k)/(d n).h)/ε) atTop (𝓝 ε) := by
      simpa using ((tendsto_const_nhds (x := ε)).mul h1).add (((hi.add hlre).add h2).div (tendsto_const_nhds (x := ε)) he.ne')
    apply le_of_tendsto_of_tendsto hL hu
    filter_upwards [hh.eventually (eventually_ge_atTop 1)] with n hn
    exact (d n).second_error13 hn ε he
  by_contra hn
  have hp : 0<‖b-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have h := hBound (‖b-1‖/2) (by positivity)
  linarith

-- Step11 gives a nonzero limit (or divergence) incompatible with J→0.
theorem intermediate_convergent_moments_impossible13 (d : ℕ → Counterexample12) (l b : ℂ)
    (hh : Tendsto (fun n => (d n).h) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop atTop)
    (hl : Tendsto (fun n => (d n).mean13) atTop (𝓝 l))
    (hb : Tendsto (fun n => (d n).second13) atTop (𝓝 b)) : False := by
  have hJ := intermediate_J_limit13 d hh hk
  have hS : ∀ᶠ n in atTop, (d n).S≤3*(d n).k := by
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    exact (d n).second_budget13 hn
  have hTail : ∀ δ : ℝ, 0<δ → δ≤1 →
      (∀ᶠ n in atTop, δ≤(d n).h) ∧
      Tendsto (fun n => (d n).k*∫ x in δ..(d n).h, ‖arrayF10 (d n).q x‖) atTop (𝓝 0) := by
    intro δ hδ _
    exact intermediate_tail_limit13 d δ hδ hh hk
  have hEndpoint := moving_endpoint_complete11 (fun n => (d n).m) (fun n => (d n).q)
    (fun n => (d n).k) (fun n => (d n).h) 3 1 (fun n j => ((d n).qlt j).le)
    (by norm_num) (by norm_num) hk (Eventually.of_forall (fun n => (d n).are)) hS hTail
  rcases intermediate_moment_limits13 d l b hh hk hl hb with hpos | ⟨hl0,hb1⟩
  · have hlim := (hEndpoint.1 l hpos hl).norm
    have hlim' : Tendsto (fun n => ‖(d n).J 0‖) atTop (𝓝 ‖Complex.exp l/l‖) := by
      simpa only [Counterexample12.J,endpointJ9,sub_zero,endpointF9,arrayF10,Counterexample12.q] using hlim
    have he := tendsto_nhds_unique hJ hlim'
    have hln : l≠0 := by intro hz; rw [hz,Complex.zero_re] at hpos; linarith
    have hp := norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero l) hln)
    linarith
  · have hl' : Tendsto (fun n => (d n).mean13) atTop (𝓝 0) := by simpa [hl0] using hl
    have hb' : Tendsto (fun n => (d n).second13) atTop (𝓝 ((1:ℝ):ℂ)) := by simpa [hb1] using hb
    have hdiv := hEndpoint.2 1 (by norm_num) hl' hb'
    have hdiv' : Tendsto (fun n => ‖(d n).J 0‖) atTop atTop := by
      convert hdiv using 1
      funext n
      simp only [Counterexample12.J,endpointJ9,sub_zero,endpointF9,arrayF10,Counterexample12.q,norm_mul,Complex.norm_of_nonneg (d n).kpos.le] <;> rfl
    have hbad := hdiv'.eventually (eventually_ge_atTop 1)
    have hsmall := hJ.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
    exact (hbad.and hsmall).exists.elim (fun n hn => (not_lt_of_ge hn.1) hn.2)

-- Compactness in C, not in the space of measures.
theorem intermediate_scale_exclusion13 (d : ℕ → Counterexample12)
    (hh : Tendsto (fun n => (d n).h) atTop atTop)
    (hk : Tendsto (fun n => (d n).k) atTop atTop) : False := by
  have hfreq : ∃ᶠ n in atTop, (d n).mean13∈Metric.closedBall (0:ℂ) 3 := by
    apply Filter.Eventually.frequently
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    simpa [Metric.mem_closedBall,dist_eq_norm] using (d n).mean_bound13 hn
  obtain ⟨l,_,φ,hφ,hl⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  let e := d ∘ φ
  have hk' : Tendsto (fun n => (e n).k) atTop atTop := hk.comp hφ.tendsto_atTop
  have hfreq' : ∃ᶠ n in atTop, (e n).second13∈Metric.closedBall (0:ℂ) 3 := by
    apply Filter.Eventually.frequently
    filter_upwards [hk'.eventually (eventually_ge_atTop 1)] with n hn
    have hz := (e n).second_budget13 hn
    have hnorm : ‖(e n).second13‖≤3 := by
      unfold Counterexample12.second13
      rw [norm_div,Complex.norm_of_nonneg (e n).kpos.le]
      apply (div_le_iff₀ (e n).kpos).2
      exact (arrayB_norm10 (e n).q).trans hz
    simpa [Metric.mem_closedBall,dist_eq_norm] using hnorm
  obtain ⟨b,_,ψ,hψ,hb⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq'
  let f := e ∘ ψ
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  exact intermediate_convergent_moments_impossible13 f l b (hh.comp hφψ) (hk.comp hφψ) (hl.comp hψ.tendsto_atTop) hb

-- Interface with the normalization and Schur factorization of Step7–8C.
theorem intermediate_scale_normalized_exclusion13
    (m : ℕ → ℕ) (a : ℕ → ℝ) (y v : ∀ n, Fin (m n) → ℂ)
    (hmpos : ∀ n : ℕ, 0 < m n) (ha : ∀ n : ℕ, 0≤a n)
    (hb : ∀ n, otherBudget (y n) 0 = (m n:ℝ)+1)
    (hex : ∀ n (w : ℂ), Critical (a n:ℂ) (y n) w → 1<‖gcCentre (m n) (a n:ℂ)-w‖)
    (hv : ∀ n i, y n i≠0 → v n i=unitDirection7 (y n i))
    (hvn : ∀ n i, ‖v n i‖≤1) (hvs : ∀ n, ‖∑ i, v n i‖≤1)
    (hm : Tendsto m atTop atTop)
    (hh : Tendsto (fun n => realCentre8 (m n) (a n)) atTop atTop)
    (hk : Tendsto (fun n => endpointK9 (m n) (realCentre8 (m n) (a n))) atTop atTop) : False := by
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
  exact intermediate_scale_exclusion13 d hh hk


end
end Borcea

#print axioms Borcea.Counterexample12.kCne13
#print axioms Borcea.Counterexample12.hCne13
#print axioms Borcea.Counterexample12.weight_nonneg13
#print axioms Borcea.Counterexample12.weight_sum13
#print axioms Borcea.Counterexample12.shift_eq13
#print axioms Borcea.Counterexample12.shift_norm13
#print axioms Borcea.Counterexample12.shift_le13
#print axioms Borcea.Counterexample12.deficit_nonneg13
#print axioms Borcea.Counterexample12.shift_sum13
#print axioms Borcea.Counterexample12.deficit_sum13
#print axioms Borcea.Counterexample12.mean_disk13
#print axioms Borcea.Counterexample12.mean_bound13
#print axioms Borcea.Counterexample12.q_norm_sum13
#print axioms Borcea.Counterexample12.second_budget13
#print axioms Borcea.Counterexample12.small_weight_q13
#print axioms Borcea.Counterexample12.large_q_weight13
#print axioms Borcea.Counterexample12.shift_quadratic_deficit13
#print axioms Borcea.Counterexample12.second_error13
#print axioms Borcea.log_one_add_linear13
#print axioms Borcea.log_one_add_slope13
#print axioms Borcea.Counterexample12.factor_tail13
#print axioms Borcea.Counterexample12.product_tail13
#print axioms Borcea.Counterexample12.pi_small13
#print axioms Borcea.intermediate_tail_integral13
#print axioms Borcea.intermediate_exp_inv13
#print axioms Borcea.intermediate_tail_limit13
#print axioms Borcea.intermediate_J_limit13
#print axioms Borcea.intermediate_moment_limits13
#print axioms Borcea.intermediate_convergent_moments_impossible13
#print axioms Borcea.intermediate_scale_exclusion13
#print axioms Borcea.intermediate_scale_normalized_exclusion13
