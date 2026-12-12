import Borcea.Step5

/-! # Narrow angular span in degree four

Write S for the sum of the three reciprocal radii, p for their product.
If each projected cosine is at least 47/50, the first moment forces
S below 1.52. The Schur inequality then has nonnegative coefficients.
AM-GM puts its minimum at equal radii for fixed S. -/
namespace Borcea.Small.Quartic

private theorem scalar {S : ℝ} (hl : 7/6 ≤ S) (hu : S ≤ 38/25) :
    1 < 47/50*(S-2*S^5/27)+16*S^6/729 := by
  let t := S-7/6
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have hu' : t ≤ 1/2 := by unfold t; linarith
  have h₂ : t^2 ≤ t/2 := by linarith only [mul_le_mul_of_nonneg_left hu' ht]
  have h₃ : t^3 ≤ t/4 := by linarith only [mul_le_mul_of_nonneg_left h₂ ht,h₂]
  rw [show S=t+7/6 by unfold t;ring]
  linarith only [ht,h₂,h₃,pow_nonneg ht 4,pow_nonneg ht 5,pow_nonneg ht 6]

private theorem compare {S p q : ℝ} (hl : 7/6 ≤ S) (hu : S ≤ 38/25)
    (hp : 0 ≤ p) (hp' : 27*p ≤ S^3) (hq : 3*q ≤ S^2) :
    1 < 47/50*(S-6*p*q)+16*p^2 := by
  have he : 0 ≤ 2*(47/50)*S^2-16*(S^3/27+p) := by
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg S),hp',sq_nonneg S]
  have h := mul_nonneg (show 0 ≤ S^3/27-p by linarith only [hp']) he
  linarith only [scalar hl hu,h,mul_le_mul_of_nonneg_left hq hp]

private theorem pair {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 127/100) :
    0 ≤ 1-6*u^2*v^2 := by
  have hp : u*v ≤ 405/1000 := by
    linarith only [sq_nonneg (u-v),pow_le_pow_left₀ (add_nonneg hu hv) h 2]
  linarith only [pow_le_pow_left₀ (mul_nonneg hu hv) hp 2]

theorem narrow {u v w h L : ℝ}
    (hu : 1/4 ≤ u) (hv : 1/4 ≤ v) (hw : 1/4 ≤ w)
    (hs : 7/6 ≤ u+v+w) (hh : 47/50 ≤ h) (hl : h ≤ L)
    (hm : h*(u+w)+L*v ≤ 57/40)
    (hc : h*(u*(1-6*v^2*w^2)+w*(1-6*u^2*v^2))+L*v*(1-6*u^2*w^2) ≤
      1-(4*u*v*w)^2) : False := by
  have hu' : 0 ≤ u := by linarith only [hu]
  have hv' : 0 ≤ v := by linarith only [hv]
  have hw' : 0 ≤ w := by linarith only [hw]
  have hS : u+v+w ≤ 38/25 := by
    linarith only [hm,mul_le_mul_of_nonneg_right hh (add_nonneg hu' hw'),
      mul_le_mul_of_nonneg_right (hh.trans hl) hv']
  have hq : 3*(u*v+v*w+w*u) ≤ (u+v+w)^2 := by
    linarith only [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
  have hp : 27*(u*v*w) ≤ (u+v+w)^3 := by
    have hh := amgm_fin_pow (by decide : 0 < 3) ![u,v,w]
      (by intro i;fin_cases i <;> assumption)
    simp [Fin.prod_univ_three,Fin.sum_univ_three] at hh
    linarith only [hh]
  have hx := compare hs hS (mul_nonneg (mul_nonneg hu' hv') hw') hp hq
  have a := mul_nonneg hu' (pair hv' hw' (by linarith only [hS,hu]))
  have b := mul_nonneg hv' (pair hu' hw' (by linarith only [hS,hv]))
  have c := mul_nonneg hw' (pair hu' hv' (by linarith only [hS,hw]))
  linarith only [hx,hc,mul_le_mul_of_nonneg_right hh (add_nonneg a c),
    mul_le_mul_of_nonneg_right (hh.trans hl) b]

end Borcea.Small.Quartic
