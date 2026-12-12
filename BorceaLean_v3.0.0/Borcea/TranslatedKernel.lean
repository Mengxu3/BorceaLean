import Borcea.Translated
import Borcea.TranslatedQuadratic
import Borcea.Kernel

/-! # Uniform radial envelope for small translations

An exponential cubic minorant avoids locating the critical radii of
the logarithm. All inequalities remain valid at vanishing factors.
-/

namespace Borcea.Translation
noncomputable section

private theorem exp_cubic (x : ℝ) :
    1+x+x^2/2+x^3/6 ≤ Real.exp x := by
  let P (s : ℝ) := 1+s+s^2/2+s^3/6
  let f (t : ℝ) := Real.exp (-(t*x)) * P (t*x)
  let g (t : ℝ) := -(t^3*x^4*Real.exp (-(t*x))/6)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have d := (hasDerivAt_id' t).mul_const x
    have hd' := d.neg.exp.mul (((d.const_add 1).add ((d.pow 2).div_const 2)).add ((d.pow 3).div_const 6))
    unfold f g P
    convert hd' using 1
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hg : g t ≤ 0 := by
    have ht' := ht.1
    unfold g
    exact neg_nonpos.mpr (by positivity)
  rw [he] at hg
  simp [f, P, Real.exp_neg] at hg
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (Real.exp_pos x))
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne']
  linarith only [hg]

private theorem polynomial_bound {t s : ℝ} (ht : -(1/2) ≤ t) (hs : 0 ≤ s)
    (hs' : s ≤ 69/1000) :
    (1+t-526/1000*s)^2 + s ≤ 1+2*t+(2*t)^2/2+(2*t)^3/6 := by
  have hs₂ : s^2 ≤ 69/1000*s := by nlinarith
  rcases le_total (-(15/100)) t with h|h
  · have h₁ := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)
    linarith only [hs, hs₂, h₁, sq_nonneg (4/5*t+526/1000*s)]
  · have h₁ : 1/10 ≤ -(t*(1+4/3*t)) := by
      linarith only [ht, h, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
    have ht' : 0 ≤ -t := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₁ ht', mul_le_mul_of_nonneg_left hs' ht',
      ht', hs, hs₂]

private theorem exp_one_inv : 365/1000 ≤ Real.exp (-1) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith [Real.exp_one_lt_d9]

private theorem envelope {w s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 69/1000)
    (hw : w < 0 → w^2+s ≤ (263/1000)^2) :
    Real.sqrt (w^2+s) ≤ Real.exp (w-1+526/1000*s) := by
  by_cases hn : w < 0
  · have hb := hw hn
    have ha : -(263/1000) ≤ w := by nlinarith
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num, hb⟩).trans ?_
    rw [show w-1+526/1000*s = -1 + (w+526/1000*s) by ring, Real.exp_add]
    have h : 73/100 ≤ Real.exp (w+526/1000*s) := by
      linarith [Real.add_one_le_exp (w+526/1000*s)]
    linarith only [mul_le_mul exp_one_inv h (by norm_num) (Real.exp_pos _).le]
  have hw₀ := le_of_not_gt hn
  rcases le_total w (1/2) with h|h
  · have hsq : Real.sqrt (w^2+s) ≤ 455/1000*(w+3/4) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by linarith only [h, hs', mul_nonneg hw₀ (sub_nonneg.mpr h)]⟩
    refine hsq.trans ?_
    rw [show w-1+526/1000*s = (-1+1/4)+(w-1/4+526/1000*s) by ring, Real.exp_add]
    refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
    · rw [Real.exp_add]
      have h₀ : 5/4 ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
      linarith only [mul_le_mul exp_one_inv h₀ (by norm_num) (Real.exp_pos _).le]
    · linarith only [hs, Real.add_one_le_exp (w-1/4+526/1000*s)]
  · let t := w-1+526/1000*s
    have ht : -(1/2) ≤ t := by dsimp [t]; linarith
    rw [Real.sqrt_le_iff, sq (Real.exp _), ← Real.exp_add, ← two_mul]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    refine le_trans ?_ (exp_cubic (2*t))
    simpa only [show 1+t-526/1000*s = w by dsimp [t]; ring] using polynomial_bound ht hs hs'


theorem near_radial {z R d f v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 234/1000)
    (hR : 0 ≤ R) (hdf : d^2+f^2=1) (hv : |v| ≤ 12/100) :
    Real.sqrt ((R-z*d)^2+z^2*f^2) ≤
      Real.exp ((1-v)*(R-z*d)-1+66/100*z^2*f^2+v+57/100*v^2) := by
  let h := 1-v
  have hp : 0 < h := by dsimp [h]; linarith [(abs_le.mp hv).2]
  have hh : h ≤ 112/100 := by dsimp [h]; linarith [(abs_le.mp hv).1]
  have hsq : h^2 ≤ (112/100)^2 := by gcongr
  have hzs : h^2*z^2 ≤ 69/1000 := by
    rw [← mul_pow]
    have hb : h*z ≤ 112/100*(234/1000) := mul_le_mul hh hz' hz (by norm_num)
    nlinarith [mul_nonneg hp.le hz]
  have hs : h^2*(z^2*f^2) ≤ 69/1000 := by
    have hfd : f^2 ≤ 1 := by nlinarith
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hfd).trans hzs
  have he := envelope (w := h*(R-z*d)) (by positivity) hs (by
    intro hn
    have hx := neg_of_mul_neg_right hn hp.le
    have hu : (R-z*d)^2+z^2*f^2 ≤ z^2 := by
      have h : z^2*d^2 + z^2*f^2 = z^2 := by rw [← mul_add, hdf, mul_one]
      linarith only [h, mul_nonpos_of_nonneg_of_nonpos hR hx.le, sq_nonneg R]
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg h), hzs])
  rw [mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hp.le] at he
  apply le_of_mul_le_mul_left _ hp
  refine he.trans ?_
  conv => rhs; lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add, Real.exp_le_exp]
  have hl : -Real.log h ≤ v+57/100*v^2 := log_slope (abs_le.mp hv).2
  change h*(R-z*d)-1+526/1000*(h^2*(z^2*f^2)) ≤
    Real.log h + (h*(R-z*d)-1+66/100*z^2*f^2+v+57/100*v^2)
  linarith only [hl, mul_le_mul_of_nonneg_right hsq (show 0 ≤ z^2*f^2 by positivity),
    show 0 ≤ z^2*f^2 by positivity]

end
end Borcea.Translation

/-! # Two supports from the quadratic bound -/

namespace Borcea.Translation
noncomputable section

/-- A radial support of slope at least .82 beyond R = 1.6 follows from
the bound at R = 1.6, by elementary growth of a distance. -/
private theorem extend_support {R p s h L : ℝ} (hp : p ≤ 234/1000) (hs : 0 ≤ s)
    (hh : 82/100 ≤ h) (hR : 8/5 ≤ R)
    (h₀ : Real.sqrt ((8/5-p)^2+s) ≤ Real.exp (h*(8/5)+L)) :
    Real.sqrt ((R-p)^2+s) ≤ Real.exp (h*R+L) := by
  let D := Real.sqrt ((8/5-p)^2+s)
  have hd : 8/5-p ≤ D := by
    exact (Real.sqrt_sq (show 0 ≤ 8/5-p by linarith)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hs))
  have hd₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hd₂ : D^2 = (8/5-p)^2+s := Real.sq_sqrt (by positivity)
  have hslope : 1 ≤ D*h := by
    nlinarith [mul_le_mul hd hh (by norm_num) hd₀]
  calc
    _ ≤ D+(R-8/5) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by linarith only [hd₂, mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hR)]⟩
    _ ≤ D*(1+h*(R-8/5)) := by
      linarith only [mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hR)]
    _ ≤ Real.exp (h*(8/5)+L) * Real.exp (h*(R-8/5)) :=
      mul_le_mul h₀ (by linarith only [Real.add_one_le_exp (h*(R-8/5))])
        (by nlinarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem unit_projection {x y d f : ℝ} (hxy : x^2+y^2 ≤ 1/9) (hdf : d^2+f^2=1) :
    |x*d+y*f| ≤ 1/3 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  have h : (x^2+y^2)*(d^2+f^2) ≤ 1/9 := by rwa [hdf, mul_one]
  linarith only [h, sq_nonneg (x*f-y*d)]

theorem uniform_support {a b x y G : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 9/25)
    (hb : 35/100 ≤ b) (hb' : b ≤ 1) (hxy : x^2+y^2 ≤ 1/9)
    (hG : ∀ d f : ℝ, d^2+f^2=1 →
      66/100*(1-b)^2*f^2+57/100*(x*d+y*f)^2+(1-b)*d*(x*d+y*f) ≤ G) :
    DoubleSupport (a*(1-b)) (a*x) (a*y) (a/3) (4/5*a)
      1 (-1+G*a^2) (a*x-a*(1-b)) (a*y) := by
  intro R d f hR hdf
  have hz : 0 ≤ a*(1-b) := mul_nonneg ha (sub_nonneg.mpr hb')
  have hz' : a*(1-b) ≤ 234/1000 := by
    linarith only [mul_le_mul ha' (show 1-b ≤ 65/100 by linarith) (sub_nonneg.mpr hb') (by norm_num)]
  have hv : |a*(x*d+y*f)| ≤ 12/100 := by
    rw [abs_mul, abs_of_nonneg ha]
    linarith only [mul_le_mul ha' (unit_projection hxy hdf) (abs_nonneg _) (by norm_num)]
  have hs (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt ((r-a*(1-b)*d)^2+(a*(1-b))^2*f^2) ≤
        Real.exp ((1-a*x*d-a*y*f)*r+(-1+G*a^2)+(a*x-a*(1-b))*d+a*y*f) := by
    refine (near_radial hz hz' hr hdf hv).trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (hG d f hdf) (sq_nonneg a)]
  refine ⟨hs R hR, ?_⟩
  have hu : a*(x*d+y*f) ≤ a/3 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (unit_projection hxy hdf)).2 ha]
  have hl : -a/3 ≤ a*(x*d+y*f) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (unit_projection hxy hdf)).1 ha]
  let h := 1-a/3-(a*x*d+a*y*f)/2
  let L := (-1+G*a^2)+(a*x-a*(1-b))*d+a*y*f+4/5*a
  have hs' (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 8/5) :
      Real.sqrt ((r-a*(1-b)*d)^2+(a*(1-b))^2*f^2) ≤ Real.exp (h*r+L) := by
    refine (hs r hr).trans (Real.exp_le_exp.mpr ?_)
    dsimp only [h,L]
    linarith only [mul_le_mul_of_nonneg_right hl hr, mul_le_mul_of_nonneg_left hr' ha]
  rw [show (1-a/3-(a*x*d+a*y*f)/2)*R+(-1+G*a^2)+(a*x-a*(1-b))*d+a*y*f+4/5*a =
    h*R+L by dsimp [h,L]; ring]
  rcases le_total R (8/5) with hr|hr
  · exact hs' R hR hr
  · have hd : d ≤ 1 := by nlinarith [sq_nonneg f]
    exact extend_support ((mul_le_of_le_one_right hz hd).trans hz')
      (by positivity) (by dsimp [h]; linarith) hr (hs' _ (by norm_num) le_rfl)

end
end Borcea.Translation

/-! # Endpoint at any shortening factor in the small-radius rectangle -/

namespace Borcea
noncomputable section

namespace Translation
private theorem form_bound {s t h d f : ℝ} (hdf : d^2+f^2=1) :
    s*d^2+t*f^2+h*d*f ≤ (s+t+Real.sqrt ((s-t)^2+h^2))/2 := by
  have he : (d^2-f^2)^2+(2*d*f)^2=1 := by
    rw [show (d^2-f^2)^2+(2*d*f)^2=(d^2+f^2)^2 by ring, hdf, one_pow]
  have h : (s-t)*(d^2-f^2)+h*(2*d*f) ≤ Real.sqrt ((s-t)^2+h^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    have h₁ : ((s-t)^2+h^2)*((d^2-f^2)^2+(2*d*f)^2) = (s-t)^2+h^2 := by
      rw [he, mul_one]
    linarith only [h₁, sq_nonneg ((s-t)*(2*d*f)-h*(d^2-f^2))]
  have hs : (s+t)*(d^2+f^2)=s+t := by rw [hdf, mul_one]
  linarith only [h, hs]

theorem form_majorant {b x y G : ℝ}
    (hG : let s := 57/100*x^2+(1-b)*x
          let t := 66/100*(1-b)^2+57/100*y^2
          let h := 114/100*x*y+(1-b)*y
          (s+t+Real.sqrt ((s-t)^2+h^2))/2 ≤ G)
    (d f : ℝ) (hdf : d^2+f^2=1) :
    66/100*(1-b)^2*f^2+57/100*(x*d+y*f)^2+(1-b)*d*(x*d+y*f) ≤ G := by
  refine le_trans ?_ hG
  refine le_trans ?_ (form_bound hdf)
  apply le_of_eq
  ring

end Translation

open Translation

theorem Residual.near_endpoint_general {m : ℕ} (r : Residual m) (ha : r.a ≤ 9/25)
    (hR : ‖primitiveMean r.a r.w‖ ≤ 9/10) {b x y G : ℝ}
    (hb : 35/100 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x^2+y^2 ≤ 1/9)
    (hG : let s := 57/100*x^2+(1-b)*x
          let t := 66/100*(1-b)^2+57/100*y^2
          let h := 114/100*x*y+(1-b)*y
          (s+t+Real.sqrt ((s-t)^2+h^2))/2 ≤ G) :
    let u := (primitiveMean r.a r.w).re/r.a
    let j := |(primitiveMean r.a r.w).im|/r.a
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((r.a*(1-b):ℝ):ℂ)‖ ≤
      r.a*b * Real.exp (1-r.a*b+((m:ℝ)*r.a^2)*(G-x*(1-u)-y*j)) := by
  dsimp only
  have ha₀ := r.pos
  let μ := primitiveMean r.a r.w
  let σ : ℝ := if 0 ≤ μ.im then 1 else -1
  have hσ : σ^2=1 := by unfold σ; split <;> norm_num
  have him : σ*μ.im = |μ.im| := by
    unfold σ
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hxy' : x^2+(y*σ)^2 ≤ 1/9 := by rwa [mul_pow, hσ, mul_one]
  have hs := uniform_support ha₀.le ha hb hb' hxy' (G := G) (fun d f hdf => by
    have h := form_majorant hG d (σ*f) (by rwa [mul_pow, hσ, one_mul])
    rw [mul_pow, hσ, one_mul, ← mul_assoc y] at h
    exact h)
  have hh : (r.a*x)^2+(r.a*(y*σ))^2 ≤ (r.a/3)^2 := by
    rw [mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hxy' (sq_nonneg r.a)]
  have hx' : x ≤ 1/3 := by nlinarith [sq_nonneg y]
  have hC : 4/5*r.a ≤ 3*2*(r.a/3)/2-r.a/3*r.a-r.a*x*r.a/2 := by
    linarith only [mul_le_mul_of_nonneg_left ha ha₀.le,
      mul_le_mul_of_nonneg_right hx' (sq_nonneg r.a), ha₀]
  have hlog : ((m:ℝ)+1)*(r.a/3)*(2-(2:ℝ)⁻¹) ≤ m*Real.log 2 := by
    have hm : 1 ≤ (m:ℝ) := by exact_mod_cast r.positive_degree
    have h : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hm, mul_le_mul_of_nonneg_left ha (show 0 ≤ (m:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ) by positivity)]
  have hz : r.a*(1-b) ≤ r.a := mul_le_of_le_one_right ha₀.le (by linarith)
  have hC₀ : r.a/3*r.a-r.a*x*r.a/2 ≤ 4/5*r.a := by
    linarith only [mul_le_mul_of_nonneg_left ha ha₀.le, ha₀,
      show 0 ≤ r.a*x*r.a by positivity]
  refine (r.translated hz (le_refl _) (by positivity) hh hC₀ hC hlog hs).trans ?_
  rw [show r.a-r.a*(1-b) = r.a*b by ring]
  have hbp : 0 ≤ b := by linarith
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hμ : μ.re ≤ 1 := (Complex.re_le_norm _).trans (hR.trans (by norm_num))
  have hu : r.a*(μ.re/r.a) = μ.re := mul_div_cancel₀ _ ha₀.ne'
  have hj : r.a*(|μ.im|/r.a) = |μ.im| := mul_div_cancel₀ _ ha₀.ne'
  have h₁ : r.a*x*μ.re ≤ r.a*x := mul_le_of_le_one_right (by positivity) hμ
  have h₂ : 0 ≤ r.a*y*|μ.im| := by positivity
  have hu' := congrArg (fun z => (m:ℝ)*r.a*x*z) hu
  have hj' := congrArg (fun z => (m:ℝ)*r.a*y*z) hj
  have him' := congrArg (fun z => ((m:ℝ)+1)*r.a*y*z) him
  dsimp only [μ] at h₁ h₂ hu' hj' him'
  linarith only [h₁, h₂, hu', hj', him']

end
end Borcea

/-! # Endpoint contribution to the small-radius integral test -/

namespace Borcea.Residual
noncomputable section

private theorem scaled_radius {a b V : ℝ} (ha : a ≤ 9/25) (hb : b ≤ 1) :
    a * Real.exp (1-a*b+V) ≤ (9/25) * Real.exp (1-b*(9/25)+V) := by
  have h : a ≤ 9/25 * Real.exp ((a-9/25)*b) := by
    linarith only [ha, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr hb),
      Real.add_one_le_exp ((a-9/25)*b)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem mean_cap {a : ℝ} (w : ℂ) (ha : 0 < a) (ha' : a ≤ 9/25) (hw : ‖w‖ ≤ 9/10) :
    ‖w‖ ≤ 9/25 * min (5/2) (Real.sqrt ((w.re/a)^2+(|w.im|/a)^2)) := by
  rw [div_pow, div_pow, sq_abs, ← add_div, show w.re^2+w.im^2=‖w‖^2 by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring, ← div_pow, Real.sqrt_sq (by positivity)]
  rcases le_total (5/2) (‖w‖/a) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h, ← mul_div_assoc, le_div_iff₀ ha, mul_comm]
    exact mul_le_mul_of_nonneg_right ha' (norm_nonneg _)

theorem near_endpoint_D {m : ℕ} (r : Residual m) (ha : r.a ≤ 9/25) (hm : 31 ≤ m)
    (hR : ‖primitiveMean r.a r.w‖ ≤ 9/10) {b k x y G : ℝ}
    (hb : 35/100 ≤ b) (hb' : b ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 3/10)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x^2+y^2 ≤ 1/9)
    (hG : let s := 57/100*x^2+(1-b)*x
          let t := 66/100*(1-b)^2+57/100*y^2
          let h := 114/100*x*y+(1-b)*y
          (s+t+Real.sqrt ((s-t)^2+h^2))/2 ≤ G) :
    let u := (primitiveMean r.a r.w).re/r.a
    let j := |(primitiveMean r.a r.w).im|/r.a
    ‖partsD r.a r.w 0 (r.a*k)‖ *
      (endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval ((r.a*(1-b):ℝ):ℂ)‖ /
        ((m:ℝ)+1)) ≤ b*(9/25)^2*(min (5/2) (Real.sqrt (u^2+j^2)) + k/(1-(9/25)*k)) *
        Real.exp (1-b*(9/25)+((m:ℝ)*r.a^2)*(G-x*(1-u)-y*j)) := by
  intro u j
  let Q := min (5/2) (Real.sqrt (u^2+j^2)) + k/(1-(9/25)*k)
  let V := ((m:ℝ)*r.a^2)*(G-x*(1-u)-y*j)
  have hpa := r.pos
  have hpb : 0 ≤ b := by linarith
  have hm' : 0 < m := by omega
  have hpk : 0 < 1-9/25*k := by linarith
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hkk := mul_le_mul_of_nonneg_right ha hk
  have hh : r.a*k < 1 := by linarith
  have hhp := sub_pos.mpr hh
  have hratio : r.a*k/(1-r.a*k) ≤ 9/25*(k/(1-9/25*k)) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) hkk hpk (by linarith)
  have hd : ‖partsD r.a r.w 0 (r.a*k)‖ ≤ ((m:ℝ)+1)*(9/25*Q) := by
    have h := partsD_bound hm' r.closed (by positivity : 0 ≤ r.a*k) hh
      (t := 0) le_rfl (by simp)
    rw [zero_mul, sub_zero, one_mul, zero_add] at h
    refine h.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    unfold Q
    rw [mul_add]
    exact add_le_add (mean_cap _ hpa ha hR) hratio
  have he := r.near_endpoint_general ha hR hb hb' hx hy hxy hG
  have hProd : 0 ≤ endpointPi9 r.a r.w := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (mul_le_mul hd (div_le_div_of_nonneg_right he (by positivity))
    (by positivity) (by positivity)).trans ?_
  change ((m:ℝ)+1)*(9/25*Q)*(r.a*b*Real.exp (1-r.a*b+V)/((m:ℝ)+1)) ≤
    b*(9/25)^2*Q*Real.exp (1-b*(9/25)+V)
  have he' := mul_le_mul_of_nonneg_left (scaled_radius (V := V) ha hb')
    (show 0 ≤ b*(9/25)*Q by positivity)
  rw [mul_assoc, mul_left_comm _ (9/25*Q), mul_div_cancel₀ _ (by positivity)]
  linarith only [he']

end
end Borcea.Residual
