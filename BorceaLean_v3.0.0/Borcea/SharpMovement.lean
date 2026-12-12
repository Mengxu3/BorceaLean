import Borcea.Step9

/-! # An exponential bound for the moving endpoint

Write z=a−x. For a critical point w the factor has modulus |z−w|/|a−w|.
Its square is affine in the inverse squared distance to a at fixed |w|.
The two signs of |w|²−az give different bounds on this distance. -/
namespace Borcea
open Real

namespace Movement

private theorem exp_poly (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    exp (2*t) ≤ (1+t+t^2/2+t^3/6+t^4/24+t^5/120+7*t^6/4320)^2 := by
  have h := exp_bound' ht hu (by decide : 0 < 6)
  rw [two_mul,exp_add,← sq]
  apply pow_le_pow_left₀ (exp_pos t).le _ 2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem low_scalar {R z x p q k E : ℝ}
    (hR : 0 ≤ R) (hz : 0 ≤ z) (hp : 0 < p) (hp' : p ≤ x) (hq : z ≤ q)
    (he : exp (1+k*(35/100)) ≤ E)
    (hd : (1+p+q-E)^2 ≤ 4*(1+(p+q)/2)*(p+q-q*E)) :
    (R+z)/(R+(x+z)) ≤ exp (R-1-k*(35/100)) := by
  have hx := hp.trans_le hp'
  have hq' := hz.trans hq
  have hf : (R+z)/(R+(x+z)) ≤ (R+q)/(R+(p+q)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp' (add_nonneg hR hq'),
      mul_le_mul_of_nonneg_left hq hp.le]
  refine hf.trans ?_
  rw [show R-1-k*(35/100)=R-(1+k*(35/100)) by ring,exp_sub,
    div_le_div_iff₀ (by positivity) (exp_pos _)]
  have h₁ : (R+q)*E ≤ (1+R+R^2/2)*(R+(p+q)) := by
    have h₂ : 0 ≤ (1+(p+q)/2)*R^2+(1+p+q-E)*R+(p+q-q*E) := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*(1+(p+q)/2) by positivity)
      linarith only [hd,sq_nonneg (2*(1+(p+q)/2)*R+(1+p+q-E))]
    linarith only [h₂,pow_nonneg hR 3]
  have h₃ : 1+R+R^2/2 ≤ exp R := by
    have h := sum_le_exp_of_nonneg hR 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R+q)).trans
    (h₁.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))

private theorem constants {a z k : ℝ}
    (hz : 35/100 ≤ z)
    (hk : (105/100 ≤ a-z ∧ z ≤ 40/100 ∧ k=55/100) ∨
      (125/100 ≤ a-z ∧ z ≤ 45/100 ∧ k=70/100) ∨
      (165/100 ≤ a-z ∧ z ≤ 55/100 ∧ k=80/100)) :
    z < a ∧ 0 ≤ k ∧ k ≤ 1 ∧ 1 ≤ (1-k^2)*a*(a-z) ∧
    ∀ R : ℝ, 0 ≤ R → (R+z)/(R+a) ≤ exp (R-1-k*(35/100)) := by
  have help {p q k E : ℝ} (hp : 0 < p) (hx : p ≤ a-z) (hu : z ≤ q)
      (hl : 0 ≤ k) (hk' : k ≤ 1) (hg : 1 ≤ (1-k^2)*(p+35/100)*p)
      (he : exp (1+k*(35/100)) ≤ E)
      (hd : (1+p+q-E)^2 ≤ 4*(1+(p+q)/2)*(p+q-q*E)) :
      z < a ∧ 0 ≤ k ∧ k ≤ 1 ∧ 1 ≤ (1-k^2)*a*(a-z) ∧
      ∀ R : ℝ, 0 ≤ R → (R+z)/(R+a) ≤ exp (R-1-k*(35/100)) := by
    refine ⟨by linarith,hl,hk',hg.trans ?_,?_⟩
    · have hn : 0 ≤ 1-k^2 := by nlinarith only [hl,hk']
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : p+35/100 ≤ a) hn)
        hx hp.le (mul_nonneg hn (by linarith))
    · intro R hR
      simpa only [sub_add_cancel] using low_scalar hR (by linarith : 0 ≤ z) hp hx hu he hd
  rcases hk with ⟨hx,hu,rfl⟩|⟨hx,hu,rfl⟩|⟨hx,hu,rfl⟩
  · apply help (E:=330/100) (by norm_num) hx hu (by norm_num) (by norm_num)
      (by norm_num) _ (by norm_num)
    rw [show (1:ℝ)+55/100*(35/100)=2*(477/800) by norm_num]
    exact (exp_poly _ (by norm_num) (by norm_num)).trans (by norm_num)
  · apply help (E:=348/100) (by norm_num) hx hu (by norm_num) (by norm_num)
      (by norm_num) _ (by norm_num)
    rw [show (1:ℝ)+70/100*(35/100)=2*(249/400) by norm_num]
    exact (exp_poly _ (by norm_num) (by norm_num)).trans (by norm_num)
  · apply help (E:=360/100) (by norm_num) hx hu (by norm_num) (by norm_num)
      (by norm_num) _ (by norm_num)
    rw [show (1:ℝ)+80/100*(35/100)=2*(16/25) by norm_num]
    exact (exp_poly _ (by norm_num) (by norm_num)).trans (by norm_num)

private theorem high_scalar {R F Y a z k : ℝ}
    (hR : 0 ≤ R) (hY : 1 ≤ Y) (hz : 35/100 ≤ z) (ha : z < a)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hg : 1 ≤ (1-k^2)*a*(a-z))
    (he : a*F^2 = z*Y^2+(a-z)*(R^2-a*z)) (ht : a*z ≤ R^2) :
    F/Y ≤ exp (R-1-k*(35/100)) := by
  have hp : 0 < z := by linarith
  have hzR : z ≤ R := by
    apply le_of_sq_le_sq _ hR
    linarith only [ht,mul_le_mul_of_nonneg_right ha.le hp.le]
  have hkz := (mul_le_of_le_one_left hp.le hk').trans hzR
  refine le_trans (b := R-k*z) ?_ ?_
  · rw [div_le_iff₀ (zero_lt_one.trans_le hY)]
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hkz) (zero_le_one.trans hY))
    apply le_of_mul_le_mul_left _ (hp.trans ha)
    have hd : 0 ≤ a*(R-k*z)^2-z-(a-z)*(R^2-a*z) := by
      linarith only [mul_nonneg hp.le (add_nonneg (sq_nonneg (R-a*k)) (sub_nonneg.mpr hg))]
    have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg Y)
    have hy := mul_le_mul_of_nonneg_left (one_le_pow₀ hY (n:=2))
      (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr ht))
    linarith only [he,hb,hy]
  · linarith only [add_one_le_exp (R-1-k*(35/100)),mul_le_mul_of_nonneg_left hz hk]

private theorem low_ratio {R F Y a z : ℝ}
    (hR : 0 ≤ R) (hY : 1 ≤ Y) (hz : 35/100 ≤ z) (ha : z < a)
    (hup : Y ≤ R+a) (he : a*F^2 = z*Y^2+(a-z)*(R^2-a*z)) (ht : R^2 ≤ a*z) :
    F/Y ≤ (R+z)/(R+a) := by
  have hp : 0 < z := by linarith
  have ha' := hp.trans ha
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hY) (by positivity)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (zero_le_one.trans hY))
  apply le_of_mul_le_mul_left _ ha'
  have hy := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (zero_le_one.trans hY) hup 2)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr ht))
  linarith only [hy,congrArg (fun x => x*(R+a)^2) he]

theorem factor {a z k : ℝ} {w : ℂ} (hd : 1 ≤ ‖(a:ℂ)-w‖)
    (hz : 35/100 ≤ z)
    (hk : (105/100 ≤ a-z ∧ z ≤ 40/100 ∧ k=55/100) ∨
      (125/100 ≤ a-z ∧ z ≤ 45/100 ∧ k=70/100) ∨
      (165/100 ≤ a-z ∧ z ≤ 55/100 ∧ k=80/100)) :
    ‖1-((a-z:ℝ):ℂ)*((a:ℂ)-w)⁻¹‖ ≤ exp (‖w‖-1-k*(35/100)) := by
  obtain ⟨ha,hl,hu,hg,hs⟩ := constants hz hk
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hd)
  have hq : 1-((a-z:ℝ):ℂ)*((a:ℂ)-w)⁻¹ = ((z:ℂ)-w)/((a:ℂ)-w) := by
    push_cast
    field_simp
    ring
  rw [hq,norm_div]
  have he : a*‖(z:ℂ)-w‖^2 = z*‖(a:ℂ)-w‖^2+(a-z)*(‖w‖^2-a*z) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rcases le_total (a*z) (‖w‖^2) with ht|ht
  · exact high_scalar (norm_nonneg _) hd hz ha hl hu hg he ht
  · have hup : ‖(a:ℂ)-w‖ ≤ ‖w‖+a := by
      simpa only [Complex.norm_of_nonneg (by linarith : 0 ≤ a),add_comm] using
        norm_sub_le (a:ℂ) w
    exact (low_ratio (norm_nonneg _) hd hz ha hup he ht).trans (hs _ (norm_nonneg _))

end Movement

theorem primitive_sharp_bound {m : ℕ} {w : Fin m → ℂ} {a x k : ℝ}
    (hd : ∀ i, 1 ≤ ‖(a:ℂ)-w i‖) (hw : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hx : 35/100 ≤ a-x)
    (hk : (105/100 ≤ x ∧ a-x ≤ 40/100 ∧ k=55/100) ∨
      (125/100 ≤ x ∧ a-x ≤ 45/100 ∧ k=70/100) ∨
      (165/100 ≤ x ∧ a-x ≤ 55/100 ∧ k=80/100)) :
    ‖endpointF9 a w x‖ ≤ Real.exp (-(m:ℝ)*k*(35/100)) := by
  rw [endpointF9,Complex.norm_prod]
  calc
    _ ≤ ∏ i, exp (‖w i‖-1-k*(35/100)) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro i _
      have h := Movement.factor (k:=k) (hd i) hx (by simpa only [sub_sub_cancel] using hk)
      simpa only [reciprocal8,sub_sub_cancel] using h
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        nsmul_eq_mul]
      linarith only [hw]

end Borcea
