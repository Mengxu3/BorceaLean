import Borcea.Radial

/-!
# The exterior logarithmic inequality

We use the weighted inequality of Section 11, with t at most one
half. A completion of the square gives the radial comparison. A
single derivative comparison gives both estimates for the secant of
the logarithm divided by its argument.
-/

namespace Borcea.Exterior
noncomputable section
open Real Set

def k (t y : ℝ) := y/(1-t*y)
def b (t y : ℝ) := log (1 + k t y * (1+t))/(1+t)
def u (t y : ℝ) := k t y / (1 + k t y*(1+t))^2
def v (t y : ℝ) := t*(b t y - k t y/(1 + k t y*(1+t)))
def base (t y : ℝ) := -log (1-t*y)/t - b t y
def lower (t α y : ℝ) := base t y + α * min (2*b t y - k t y) (u t y - v t y)

namespace Log
variable {r t d ω D z x K : ℝ}

private theorem square (ht : 0 < t) (ht' : t ≤ 1/2) (hr : t ≤ r) (hr' : r ≤ 1) (d : ℝ) :
    2*d*(1+t)*(r-t) ≤ (1-t)*d^2 + (1+t)*(r^2-t^2) := by
  apply (mul_le_mul_iff_right₀ (show 0 < 1-t by linarith)).mp
  have he := mul_nonneg (mul_nonneg (mul_nonneg ht.le (show 0 ≤ 1+t by positivity))
    (sub_nonneg.mpr hr)) (sub_nonneg.mpr hr')
  linarith only [he, sq_nonneg ((1-t)*d-(1+t)*(r-t))]

theorem geometric (ht : 0 < t) (ht' : t ≤ 1/2) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 < d) (hd' : t-r ≤ d) (hw : 0 ≤ r+ω)
    (he : 2*t*d*ω = r*(r^2-t^2-d^2)) :
    r*((1+t)-d) ≤ (1+t)*(1-r)+t*(1+t)*(r+ω) := by
  rcases le_total r t with hl|hl
  · have hrr : r*(1+r) ≤ t*(1+t) := by gcongr
    have hrt : t*(1+t) ≤ (1+t)*(1-r) := by nlinarith
    have hd'' : 1+t-d ≤ 1+r := by linarith
    exact ((mul_le_mul_of_nonneg_left hd'' hr).trans (hrr.trans hrt)).trans
      (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_left (square ht ht' hl hr' d) hr
  apply (mul_le_mul_iff_right₀ (show 0 < 2*d by positivity)).mp
  have h₀ := mul_nonneg (mul_nonneg hd.le (show 0 ≤ 1+t by positivity)) (sq_nonneg (1-r))
  linarith only [h, h₀, congrArg (fun z : ℝ => (1+t)*z) he]

theorem ratio (hd : 0 < d) (hd' : d ≤ D) (hz : 0 ≤ z) (hz' : z ≤ K) :
    (1+z*D) ≤ (1+K*D)/(1+K*d) * (1+z*d) := by
  have hk : 0 ≤ K := hz.trans hz'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hz')]

private theorem differential (ht : 0 < t) (hr : r ≤ 1) (hw : 0 ≤ r+ω) (hd : 0 < d)
    (hd' : d ≤ D) (hg : r*(D-d) ≤ D*(1-r)+t*D*(r+ω)) (hz : 0 ≤ z)
    (hx : 1+z*D ≤ x*(1+z*d)) :
    r/(1+z*d) - r/(1+z*D) - (1-r)*(1 - 1/(1+z*D)) -
      t*(r+ω)*x*(1/(1+z*D) - 1/(1+z*D)^2) ≤ 0 := by
  have hD := hd.trans_le hd'
  have hp : 0 < (1+z*d)*(1+z*D)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ z*(1+z*D) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ z*t*D*(r+ω) by positivity)
  have h₃ : 0 ≤ z^2*D*(1-r)*d*(1+z*D) := by
    have := sub_nonneg.mpr hr
    positivity
  have ha : 0 < 1+z*d := by positivity
  have hb : 0 < 1+z*D := by positivity
  field_simp
  linarith only [h₁,h₂,h₃]

theorem secant (ht : 0 < t) (hr : r ≤ 1) (hw : 0 ≤ r+ω) (hd : 0 < d)
    (hd' : d ≤ D) (hg : r*(D-d) ≤ D*(1-r)+t*D*(r+ω))
    (hk : 0 ≤ K) (he : x = (1+K*D)/(1+K*d)) :
    r*(log (1+K*d)/d) - r*(log (1+K*D)/D) ≤
      (1-r)*(K - log (1+K*D)/D) + t*(r+ω)*x*(log (1+K*D)/D - K/(1+K*D)) := by
  rcases eq_or_lt_of_le hk with hk|hk
  · simp [← hk]
  have hD := hd.trans_le hd'
  let f (z : ℝ) := r*(log (1+z*d)/d) - r*(log (1+z*D)/D) -
    (1-r)*(z - log (1+z*D)/D) - t*(r+ω)*x*(log (1+z*D)/D - z/(1+z*D))
  let g (z : ℝ) := r/(1+z*d) - r/(1+z*D) - (1-r)*(1 - 1/(1+z*D)) -
      t*(r+ω)*x*(1/(1+z*D) - 1/(1+z*D)^2)
  have hder (z : ℝ) (hz : z ∈ Icc 0 K) : HasDerivAt f (g z) z := by
    have hz' := hz.1
    have hf (c : ℝ) (hc : 0 < c) :
        HasDerivAt (fun z => log (1+z*c)/c) (1/(1+z*c)) z := by
      have hp : 0 < 1+z*c := by positivity
      convert ((((hasDerivAt_id' z).mul_const c).const_add 1).log hp.ne').div_const c using 1
      field_simp
    have hv : HasDerivAt (fun z => z/(1+z*D)) (1/(1+z*D)^2) z := by
      have hp : 0 < 1+z*D := by positivity
      convert (hasDerivAt_id' z).div (((hasDerivAt_id' z).mul_const D).const_add 1)
        hp.ne' using 1
      dsimp
      ring
    have hD' := hf D hD
    have ha := ((((hf d hd).const_mul r).sub (hD'.const_mul r)).sub
      (((hasDerivAt_id' z).sub hD').const_mul (1-r))).sub
        ((hD'.sub hv).const_mul (t*(r+ω)*x))
    unfold f g
    convert ha using 1
    ring
  have hc : ContinuousOn f (Icc 0 K) := fun z hz => (hder z hz).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hg'⟩ := exists_hasDerivAt_eq_slope f g hk hc
    (fun z hz => hder z (Ioo_subset_Icc_self hz))
  have hneg : g z ≤ 0 :=
    differential ht hr hw hd hd' hg hz.1.le (he.symm ▸ ratio hd hd' hz.1.le hz.2.le)
  rw [hg', div_nonpos_iff] at hneg
  have hzero : f 0 = 0 := by simp [f]
  have hlast : f K ≤ 0 := by rcases hneg with h|h <;> linarith [h.1,h.2]
  dsimp [f] at hlast
  linarith only [hlast]

end Log
end
end Borcea.Exterior
