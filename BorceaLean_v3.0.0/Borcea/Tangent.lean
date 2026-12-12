import Borcea.TangentScalar
import Borcea.Step5

/-!
# The tangent argument in Sections 2 and 3

Let X be the list of transformed roots, l the center of the exclusion disk
and R the transformed distance scale. The product bound handles the closed
disk. The tangent at its boundary, corrected by the logarithm, handles every
other center. The three scalar comparisons are in TangentScalar.
-/

namespace Borcea.Tangent
open Real
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {X : Fin n → ℂ} {l p e z : ℂ} {x u R L d r C H : ℝ}

private theorem support {a : ℂ} (ha : 0 < ‖a‖) (e : ℂ) (t : ℝ) :
    ‖a‖ + t*((conj e * a).re/‖a‖) ≤ ‖a + (t:ℂ)*e‖ := by
  have h := Complex.re_le_norm (conj a * (a + (t:ℂ)*e))
  rw [norm_mul, Complex.norm_conj, mul_add, Complex.conj_mul', ← mul_assoc,
    mul_comm (conj a) (t:ℂ), mul_assoc, Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have he : (conj a * e).re = (conj e * a).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [he] at h
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add, mul_left_comm ‖a‖ t, mul_div_cancel₀ _ ha.ne']
  linarith

private theorem tangent_one {a : ℂ} (hR : 0 < R) (hd₀ : 0 < d) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (h : ∀ t, d ≤ t → 1/t-t+2*log t ≤ L) (hd : d ≤ ‖a‖/R) (he : ‖e‖ = 1) :
    1 + log (‖a‖/R) + u/2*((conj e * a).re/R + R*(e*a⁻¹).re - L) ≤
      ‖a + ((u*R:ℝ):ℂ)*e‖/R := by
  have hp : 0 < ‖a‖ := by
    rw [← div_mul_cancel₀ ‖a‖ hR.ne']
    exact mul_pos (hd₀.trans_le hd) hR
  have hv : (conj e*a).re/‖a‖ ≤ 1 := by
    rw [div_le_one hp]
    simpa only [norm_mul,Complex.norm_conj,he,one_mul] using Complex.re_le_norm (conj e*a)
  have h₁ : (‖a‖/R)*((conj e*a).re/‖a‖) = (conj e*a).re/R := by
    field_simp
  have h₂ : ((conj e*a).re/‖a‖)/(‖a‖/R) = R*(e*a⁻¹).re := by
    rw [← div_eq_mul_inv, Complex.div_re, Complex.normSq_eq_norm_sq,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  have hb := scalar_tangent (hd₀.trans_le hd) (h _ hd) hv hu hu'
  rw [h₁,h₂] at hb
  refine hb.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (support hp e (u*R)) hR.le))
  field_simp

private theorem center_projection (X : Fin n → ℂ) (he : ‖e‖ = 1)
    (hp : p-l = (↑(r:ℝ):ℂ)*e)
    (hcent : ‖∑ i, (X i-l)‖ ≤ (n:ℝ)*(C)) :
    (n:ℝ)*(r - C) ≤ (conj e*(∑ i, (p-X i))).re := by
  have heq (i : Fin n) : p-X i = p-l-(X i-l) := by ring
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hp, mul_sub (conj e), ← mul_assoc, mul_comm (conj e) (n:ℂ), mul_assoc (n:ℂ),
    ← mul_assoc (conj e), mul_comm (conj e) (↑(r:ℝ):ℂ), mul_assoc (↑(r:ℝ):ℂ),
    Complex.conj_mul',he, Complex.ofReal_one,one_pow,mul_one,Complex.sub_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h := Complex.re_le_norm (conj e * (∑ i, (X i-l)))
  rw [norm_mul,Complex.norm_conj,he,one_mul] at h
  linarith only [h,hcent]

private theorem sum_log (hR : 0 < R) (hprod : R^n < ∏ i, ‖p-X i‖)
    (hn : ∀ i, 0 < ‖p-X i‖) :
    0 < ∑ i, log (‖p-X i‖/R) := by
  have h := log_lt_log (pow_pos hR n) hprod
  rw [log_pow,log_prod _ _ (fun i _ => (hn i).ne')] at h
  simp_rw [fun i => log_div (hn i).ne' hR.ne']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact sub_pos.mpr h

private theorem sum_div (f : Fin n → ℝ) (t : ℝ) :
    ∑ i, f i / t = (∑ i, f i) / t := by simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem aggregate (hR : 0 < R) (hd₀ : 0 < d) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (h : ∀ t, d ≤ t → 1/t-t+2*log t ≤ L) (hd : ∀ i, d ≤ ‖p-X i‖/R)
    (he : ‖e‖ = 1) (hz : z = p+((u*R:ℝ):ℂ)*e)
    (hprod : R^n < ∏ i, ‖p-X i‖)
    (hproj : (n:ℝ)*L ≤ (conj e*(∑ i, (p-X i))).re/R +
      R*(e*(∑ i, (p-X i)⁻¹)).re) :
    (n:ℝ)*R < ∑ i, ‖X i-z‖ := by
  have hlog := sum_log hR hprod (fun i => by
    rw [← div_mul_cancel₀ ‖p-X i‖ hR.ne']
    exact mul_pos (hd₀.trans_le (hd i)) hR)
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => tangent_one hR hd₀ hu hu' h (hd i) he)
  have heq (i : Fin n) : ‖p-X i + (↑(u*R:ℝ):ℂ)*e‖ = ‖X i-z‖ := by
    rw [norm_sub_rev, hz, show p + (↑(u*R:ℝ):ℂ)*e-X i = p-X i+(↑(u*R:ℝ):ℂ)*e by ring]
  simp_rw [heq] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_div, ← Finset.mul_sum,
    ← Complex.re_sum, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, sum_div] at hsum
  rw [← lt_div_iff₀ hR]
  exact lt_of_lt_of_le ((lt_add_of_pos_right _ hlog).trans_le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hproj)))) hsum

private theorem project_tangent (hR : 0 < R) (hR' : R < 1)
    (hH : 0 ≤ H) (hL : L ≤ (r-C)/R-H) (he : ‖e‖ = 1)
    (hcent : (n:ℝ)*(r-C) ≤ (conj e*(∑ i, (p-X i))).re)
    (hlog : ‖∑ i, (p-X i)⁻¹‖ ≤ (n:ℝ)*H) :
    (n:ℝ)*L ≤ (conj e*(∑ i, (p-X i))).re/R + R*(e*(∑ i, (p-X i)⁻¹)).re := by
  have h₁ : (n:ℝ)*((r-C)/R) ≤ (conj e*(∑ i, (p-X i))).re/R := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcent hR.le
  have h₂ : -(n:ℝ)*H ≤ R*(e*(∑ i, (p-X i)⁻¹)).re := by
    have h' := Complex.re_le_norm (-(e*(∑ i, (p-X i)⁻¹)))
    rw [Complex.neg_re,norm_neg,norm_mul,he,one_mul] at h'
    have ht := mul_le_mul_of_nonneg_left (h'.trans hlog) hR.le
    linarith only [ht, mul_le_of_le_one_left (by positivity : 0 ≤ (n:ℝ)*H) hR'.le]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) n)]

private theorem short_ray (hn : 0 < n) (hR : 0 < R) (h1 : C ≤ r)
    (hcent : ‖∑ i, (X i-l)‖ ≤ (n:ℝ)*(C))
    (hz : ∑ i, ‖X i-z‖ ≤ (n:ℝ)*R) :
    (‖z-l‖-r)/R ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ)*‖z-l‖ ≤ (n:ℝ)*R + (n:ℝ)*(r) := by
    have hs : ∑ i, (X i-l) - ∑ i, (X i-z) = (n:ℂ)*(z-l) := by
      rw [← Finset.sum_sub_distrib]
      simp only [show ∀ i, X i-l-(X i-z) = z-l from fun _ => by ring, Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₁ := norm_sub_le (∑ i, (X i-l)) (∑ i, (X i-z))
    rw [hs,norm_mul,Complex.norm_natCast] at h₁
    have h₂ := (norm_sum_le Finset.univ (fun i => X i-z)).trans hz
    linarith only [h₁,h₂,hcent,mul_le_mul_of_nonneg_left h1 hn'.le]
  rw [div_le_one hR]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [ht]

/-- General disk-to-plane extension by a tangent at the boundary.
C bounds the centroid displacement and H the normalized reciprocal sum. -/
theorem exclude_disk (hn : 0 < n) (hp : 0 < R) (hR' : R < 1)
    (hr : 0 < r) (hc : C ≤ r) (hH : 0 ≤ H) (hL : L ≤ (r-C)/R-H) (hd₀ : 0 < d)
    (hremainder : ∀ t, d ≤ t → 1/t-t+2*log t ≤ L)
    (hcent : ‖∑ i, (X i-l)‖ ≤ (n:ℝ)*C)
    (hsep : ∀ i, d ≤ (‖X i-l‖-r)/R)
    (hprod : ∀ p : ℂ, ‖p-l‖ ≤ r → R^n < ∏ i, ‖p-X i‖)
    (hlog : ∀ p : ℂ, ‖p-l‖ = r → ‖∑ i, (p-X i)⁻¹‖ ≤ (n:ℝ)*H) :
    (n:ℝ)*R < ∑ i, ‖X i-z‖ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_contra! hbad
  by_cases inside : ‖z-l‖ ≤ r
  · have h := (hprod z inside).trans_le (amgm_fin_pow hn _ (fun _ => norm_nonneg _))
    simp_rw [norm_sub_rev z] at h
    exact (not_lt_of_ge (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn'.le)
      ((div_le_iff₀ hn').mpr (by rw [mul_comm]; exact hbad)) n)) h
  let e := (z-l)/(‖z-l‖:ℂ)
  have hnz : 0 < ‖z-l‖ := by linarith
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hnz,div_self hnz.ne']
  let p := l + (↑(r:ℝ):ℂ)*e
  let u := (‖z-l‖-r)/R
  have hp' : p-l = (↑(r:ℝ):ℂ)*e := by unfold p; ring
  have heq : ‖p-l‖ = r := by
    rw [hp',norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hz : z = p+((u*R:ℝ):ℂ)*e := by
    have hid : (‖z-l‖:ℂ)*e = z-l := mul_div_cancel₀ _ (by exact_mod_cast hnz.ne')
    unfold u p
    rw [div_mul_cancel₀ _ hp.ne',Complex.ofReal_sub]
    linear_combination -hid
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (le_of_not_ge inside)) hp.le
  have hu' : u ≤ 1 := short_ray hn hp hc hcent hbad
  have hd (i) : d ≤ ‖p-X i‖/R := by
    have h := norm_sub_norm_le (X i-l) (p-l)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (X i) p, heq] at h
    exact (hsep i).trans (div_le_div_of_nonneg_right h hp.le)
  exact (not_lt_of_ge hbad) (aggregate hp hd₀ hu hu' hremainder hd he hz
    (hprod p heq.le) (project_tangent hp hR' hH hL he (center_projection X he hp' hcent) (hlog p heq)))

/-- Exclusion of all centers from the tangent and disk bounds.
The scalar x is the square root of λ in the paper. -/
theorem exclude (hn : 0 < n) (hR : 9/10 ≤ R) (hR' : R < 1)
    (hx : 0 < x) (hx2 : x^2 = 1-R^2)
    (hcent : ‖∑ i, (X i-l)‖ ≤ (n:ℝ)*(R*√2*min (x^2) (1/12)))
    (hsep : ∀ i, 1-13/10*x^2 ≤ ‖X i-l‖)
    (hprod : ∀ p : ℂ, ‖p-l‖ ≤ x/2 → R^n < ∏ i, ‖p-X i‖)
    (hlog : ∀ p : ℂ, ‖p-l‖ = x/2 → ‖∑ i, (p-X i)⁻¹‖ ≤ (n:ℝ)*(3*x^6)) :
    (n:ℝ)*R < ∑ i, ‖X i-z‖ := by
  have hp : 0 < R := by linarith
  have hbound : x^2 ≤ 19/100 := by nlinarith
  have hc : R*√2*min (x^2) (1/12) ≤ x/2 := by
    have h' := lower_pos hx hbound
    unfold lower at h'
    have ht := mul_le_of_le_one_left
      (by positivity : 0 ≤ √2 * min (x^2) (1/12)) hR'.le
    linarith only [ht,h',show 0 ≤ x^6 by positivity]
  refine exclude_disk (L := lower x) hn hp hR' (by positivity) hc (by positivity)
    ?_ (floor_pos hx hbound) (fun _ ht => (remainder hx hbound ht).le)
    hcent (fun i => floor_distance hp hx hbound hx2 (sub_le_sub_right (hsep i) _)) hprod hlog
  unfold lower
  rw [sub_le_sub_iff_right, le_div_iff₀ hp]
  linarith only [mul_le_of_le_one_right hx.le hR'.le]

/-- The same argument for the three small degrees, with one common
bound on c+H. Here c and H are the coefficients after dividing by x. -/
theorem exclude_small {c : ℝ} (hn : 0 < n) (hR : 9/10 ≤ R) (hR' : R < 1)
    (hx : 0 < x) (hx2 : x^2=1-R^2) (hx' : x^2 ≤ 12/100)
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hch : c+H ≤ 57/100)
    (hcent : ‖∑ i, (X i-l)‖ ≤ (n:ℝ)*(c*x))
    (hsep : ∀ i, 1-145/100*x^2 ≤ ‖X i-l‖)
    (hprod : ∀ p : ℂ, ‖p-l‖ ≤ 7*x/10 → R^n < ∏ i, ‖p-X i‖)
    (hlog : ∀ p : ℂ, ‖p-l‖ = 7*x/10 → ‖∑ i, (p-X i)⁻¹‖ ≤ (n:ℝ)*(H*x)) :
    (n:ℝ)*R < ∑ i, ‖X i-z‖ := by
  have hp : 0 < R := by linarith
  have hl : 13/100*x + H*x ≤ 7*x/10 - c*x := by
    linarith only [mul_le_mul_of_nonneg_right hch hx.le]
  have hk : 0 ≤ 13/100*x + H*x := by positivity
  have hr : c*x ≤ 7*x/10 := by linarith [mul_nonneg hc hx.le]
  have hd : 0 < 1-111/100*x := by nlinarith
  refine exclude_disk (L := 13/100*x) hn hp hR' (by positivity) hr (by positivity) ?_
    hd (fun _ ht => small_remainder hx hx' ht) hcent
    (fun i => small_floor hp hx hx' hx2 (hsep i)) hprod hlog
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  exact (mul_le_of_le_one_right hk hR'.le).trans hl

end
end Borcea.Tangent
