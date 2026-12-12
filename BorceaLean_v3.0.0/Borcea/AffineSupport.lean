import Borcea.AffineLog

/-! # Verifying the radial partition on all directions

The tangent at T majorizes the logarithm of the squared distance. At a
fixed radius the resulting constraint is linear on the unit circle. It
is enough to check the two ends of the radial interval, since after
taking the tangent the constraint is quadratic and convex in radius.
-/

namespace Borcea.Affine
noncomputable section

private theorem unit_dot {d f x y B : ℝ} (hdf : d^2+f^2=1)
    (hb : 0 ≤ B) (hxy : x^2+y^2 ≤ B^2) : x*d+y*f ≤ B := by
  apply le_of_sq_le_sq _ hb
  have h : (x^2+y^2)*(d^2+f^2) ≤ B^2 := by rwa [hdf, mul_one]
  linarith only [h, sq_nonneg (x*f-y*d)]

private theorem cone_spec {p q b c e g : Nat} (h : cone p q b c e g = true)
    {d f : ℝ} (hdf : d^2+f^2=1) :
    ((c:ℝ)-b)*d + ((g:ℝ)-e)*f ≤ (p:ℝ)-q := by
  simp only [cone, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : (b:ℝ)*b+c*c+e*e+g*g+2*p*q ≤ p*p+q*q+2*(b*c+e*g:ℝ) := by
    exact_mod_cast h.2
  push_cast at h'
  exact unit_dot hdf (sub_nonneg.mpr (by exact_mod_cast h.1)) (by linarith only [h'])

def value (n : Nat) : ℝ := (n:ℝ)/D

theorem value_nonneg (n : Nat) : 0 ≤ value n := by unfold value; positivity

def Slope.height (s : Slope) (R d f : ℝ) : ℝ :=
  (value s.t-value s.x*d-value s.y*f)*R+(value s.L-2)+(value s.u-1)*d+(value s.v-1)*f

theorem Slope.node_sound {s : Slope} {r T U : Nat} (h : s.node r T U = true)
    {d f : ℝ} (hdf : d^2+f^2=1) :
    (value r)^2+(value s.z)^2-2*(value s.z)*(value r)*d ≤
      value T*(2*s.height (value r) d f + 1 - (value U-20)) := by
  unfold node at h
  have h' := cone_spec h hdf
  push_cast at h'
  have hd : 0 < (D:ℝ) := by norm_num [D]
  unfold height value
  field_simp
  linarith only [h']

private theorem interpolate {l r R z d t a T U : ℝ}
    (hl : l^2+z^2-2*z*l*d ≤ T*(2*(t*l+a)+1-U))
    (hr : r^2+z^2-2*z*r*d ≤ T*(2*(t*r+a)+1-U)) (hlR : l ≤ R) (hrR : R ≤ r) :
    R^2+z^2-2*z*R*d ≤ T*(2*(t*R+a)+1-U) := by
  rcases eq_or_lt_of_le (hlR.trans hrR) with h|h
  · rwa [show R = l by linarith]
  have hp := sub_nonneg.mpr hrR
  have hq := sub_nonneg.mpr hlR
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hr hq,
    mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg hp hq)]

private theorem tangent {w W T U : ℝ} (hT : 0 < T) (hU : Real.log T ≤ U)
    (h : w ≤ T*(2*W+1-U)) : Real.sqrt w ≤ Real.exp W := by
  rw [Real.sqrt_le_iff, sq, ← Real.exp_add]
  refine ⟨(Real.exp_pos _).le, h.trans ?_⟩
  rw [show W+W = Real.log T + (W+W-Real.log T) by ring, Real.exp_add, Real.exp_log hT]
  apply mul_le_mul_of_nonneg_left _ hT.le
  linarith only [hU, Real.add_one_le_exp (W+W-Real.log T)]

theorem Slope.cell_sound {s : Slope} {l c : Nat} (h : s.cell l c = true)
    {R d f : ℝ} (hdf : d^2+f^2=1)
    (hl : (l:ℝ)/M ≤ R) (hr : R ≤ (right c:ℝ)/M) :
    Real.sqrt ((R-value s.z*d)^2 + (value s.z)^2*f^2) ≤ Real.exp (s.height R d f) := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hq⟩,h₁⟩,h₂⟩ := h
  have hv (n : Nat) : value (n*100000000000000) = (n:ℝ)/M := by
    unfold value
    push_cast
    norm_num [D,M]; ring
  have hu (n : Nat) : value (n*16777216000000) = (n:ℝ)/100000000 := by
    unfold value
    push_cast
    norm_num [D]; ring
  have hn := Slope.node_sound h₁ hdf
  have hm := Slope.node_sound h₂ hdf
  rw [hv, hv, hu] at hn hm
  have hpos : 0 < num c := lt_of_lt_of_le (by positivity) hp
  have he (r : ℝ) : s.height r d f =
      (value s.t-value s.x*d-value s.y*f)*r +
        ((value s.L-2)+(value s.u-1)*d+(value s.v-1)*f) := by unfold height; ring
  rw [he] at hn hm
  refine tangent (by norm_num [M]; positivity : 0 < (num c:ℝ)/M) (log_upper hp hq) ?_
  rw [he]
  refine le_trans ?_ (interpolate hn hm hl hr)
  have h' : (value s.z)^2*(d^2+f^2) = (value s.z)^2 := by rw [hdf, mul_one]
  linarith only [h']


theorem Slope.cover_sound {s : Slope} {C : List Nat} {l : Nat} (h : s.cover l C = true)
    {R d f : ℝ} (hdf : d^2+f^2=1) (hl : (l:ℝ)/M ≤ R) (hr : R ≤ 5) :
    Real.sqrt ((R-value s.z*d)^2 + (value s.z)^2*f^2) ≤ Real.exp (s.height R d f) := by
  induction C generalizing l with
  | nil => simp [cover] at h
  | cons c cs ih =>
    simp only [cover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases le_total R ((right c:ℝ)/M) with h'|h'
    · exact cell_sound h.1 hdf hl h'
    rcases h.2 with hu|hu
    · have hm : 0 < (M:ℝ) := by norm_num [M]
      exact cell_sound h.1 hdf hl (hr.trans ((le_div_iff₀ hm).mpr (by exact_mod_cast hu)))
    · exact ih hu h'

private theorem beyond {R p s t a : ℝ} (hp : p ≤ 4/5) (hs : 0 ≤ s)
    (ht : 1/4 ≤ t) (hR : 5 ≤ R)
    (h₀ : Real.sqrt ((5-p)^2+s) ≤ Real.exp (t*5+a)) :
    Real.sqrt ((R-p)^2+s) ≤ Real.exp (t*R+a) := by
  let q := Real.sqrt ((5-p)^2+s)
  have hd : 5-p ≤ q := (Real.sqrt_sq (show 0 ≤ 5-p by linarith)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hs))
  have hd₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hd₂ : q^2 = (5-p)^2+s := Real.sq_sqrt (by positivity)
  have hslope : 1 ≤ q*t := by nlinarith [mul_le_mul hd ht (by norm_num) hd₀]
  calc
    _ ≤ q+(R-5) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by linarith only [hd₂, mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hR)]⟩
    _ ≤ q*(1+t*(R-5)) := by linarith only [mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hR)]
    _ ≤ Real.exp (t*5+a)*Real.exp (t*(R-5)) :=
      mul_le_mul h₀ (by linarith only [Real.add_one_le_exp (t*(R-5))])
        (by nlinarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Slope.check_sound {s : Slope} {C : List Nat} (h : s.check C = true)
    {R d f : ℝ} (hR : 0 ≤ R) (hdf : d^2+f^2=1) :
    Real.sqrt ((R-value s.z*d)^2 + (value s.z)^2*f^2) ≤ Real.exp (s.height R d f) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz,ht⟩,hs⟩,hc⟩ := h
  rcases le_total R 5 with hr|hr
  · exact cover_sound hc hdf (by simpa using hR) hr
  have hd : 0 < (D:ℝ) := by norm_num [D]
  have h₁ : 5*(s.z:ℝ) ≤ 4*D := by exact_mod_cast hz
  have h₂ : (D:ℝ) ≤ 4*s.t := by exact_mod_cast ht
  have h₃ : 16*((s.x:ℝ)*s.x+(s.y:ℝ)*s.y) ≤ (((4*s.t-D:Nat):ℝ))^2 := by exact_mod_cast hs
  rw [Nat.cast_sub ht] at h₃
  push_cast at h₃
  have h₄ : value s.x*d+value s.y*f ≤ value s.t-1/4 := by
    apply unit_dot hdf
    · unfold value; field_simp; linarith
    · unfold value; field_simp; linarith only [h₃]
  have hh : value s.z*d ≤ 4/5 := by
    have hdd : d ≤ 1 := le_of_sq_le_sq (by linarith only [hdf, sq_nonneg f]) zero_le_one
    refine (mul_le_of_le_one_right (value_nonneg _) hdd).trans ?_
    unfold value; field_simp; linarith
  have h₅ := cover_sound hc hdf (R := 5) (by norm_num) le_rfl
  unfold height at h₅ ⊢
  simp only [add_assoc] at h₅ ⊢
  exact beyond hh (by positivity) (by linarith) hr h₅

end
end Borcea.Affine
