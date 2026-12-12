import Borcea.CentralKernelK
import Borcea.LogDisk

/-! # Schur disk evaluated with integer bounds for the coordinates -/
namespace Borcea.Central.Box
noncomputable section

private def Δ (d : Box) (h₀ h : ℕ) := (d.den h₀ h:ℝ)/10000000000^2

variable {m : ℕ} {r : Residual m} {d : Box} {h₀ h j J : ℕ} {H : ℝ}

private theorem den_pos (hd : d.Inside r) (hu : h ≤ 2000000000) : 0 < d.den h₀ h := by
  have he : 2*d.r*h ≤ 2*9000000000*2000000000 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd.rmax) hu
  unfold den S
  omega

private theorem delta_pos (hd : d.Inside r) (hu : h ≤ 2000000000) :
    0 < Δ d h₀ h := by
  have hp := den_pos (h₀ := h₀) hd hu
  unfold Δ
  positivity

private theorem delta_le (hd : d.Inside r)
    (hh : val h₀ ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000) :
    Δ d h₀ h ≤ 1-2*H*(primitiveMean r.a r.w).re+H^2 := by
  have he : 2*d.r*h ≤ S*S+h₀*h₀ := by
    have hp := den_pos (h₀ := h₀) hd hu
    unfold den at hp
    omega
  have h₁ := pow_le_pow_left₀ (vnonneg h₀) hh 2
  have h₂ := mul_le_mul hh' hd.re ((vnonneg _).trans hd.l) (vnonneg _)
  unfold Δ den
  rw [Nat.cast_sub he]
  unfold val S at *
  push_cast
  linarith only [h₁,h₂]

private theorem sub_over (x y den : ℕ) (hd : 0 < den) :
    (val x-val y) / ((den:ℝ)/10000000000^2) ≤ val ((x-y)*S*S/den+1) := by
  refine le_trans ?_ (vquo _ _ hd)
  rw [Nat.cast_mul, Nat.cast_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_cast_upper _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (by norm_num))
  unfold val S
  push_cast
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

private theorem var_upper (hd : d.Inside r) (hj : val j ≤ |(primitiveMean r.a r.w).im|) :
    1-‖primitiveMean r.a r.w‖^2 ≤ ((S*S-d.l*d.l-j*j:ℕ):ℝ)/10000000000^2 := by
  have hl := pow_le_pow_left₀ (vnonneg _) hd.l 2
  have hi := pow_le_pow_left₀ (vnonneg _) hj 2
  rw [sq_abs] at hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  have he := sub_cast_upper (S*S) (d.l*d.l)
  have hf := sub_cast_upper (S*S-d.l*d.l) (j*j)
  rw [Nat.cast_mul, Nat.cast_mul] at he
  rw [Nat.cast_mul j] at hf
  unfold val S at *
  push_cast at he
  linarith only [hl,hi,he,hf]

private theorem rad_upper (hd : d.Inside r)
    (hh : val h₀ ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000)
    (hj : val j ≤ |(primitiveMean r.a r.w).im|) :
    H*(1-‖primitiveMean r.a r.w‖^2)/meanDen (primitiveMean r.a r.w) H ≤
      val (d.rad h₀ h j) := by
  have hp := delta_pos (h₀ := h₀) hd hu
  have ht := val_limit hu
  have hh₀ := (vnonneg _).trans hh
  have hv := vnonneg h
  have hs : 0 < 1-val h^2 := by nlinarith
  have hv' : 0 ≤ 1-‖primitiveMean r.a r.w‖^2 := by nlinarith [hd.norm,norm_nonneg (primitiveMean r.a r.w)]
  have hd' : (1-val h^2)*Δ d h₀ h ≤ meanDen (primitiveMean r.a r.w) H :=
    mul_le_mul (sub_le_sub_left (pow_le_pow_left₀ hh₀ hh' 2) _) (delta_le hd hh hh' hu)
      hp.le (by nlinarith)
  have h₁ := mul_le_mul hh' (var_upper hd hj) hv' hv
  refine le_trans (div_le_div₀ (by positivity) h₁ (mul_pos hs hp) hd') ?_
  have hlim : h < S := lt_of_le_of_lt hu (by decide)
  refine le_trans ?_ (vquo _ _
    (Nat.mul_pos (Nat.sub_pos_of_lt (square_sub hlim)) (den_pos (h₀ := h₀) hd hu)))
  rw [Nat.cast_mul (S*S-h*h) _, scaled_sub hlim,
    Nat.cast_mul (S*S*h), Nat.cast_mul (S*S),Nat.cast_mul S S]
  unfold Δ val S
  push_cast
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev];ring)

private theorem center_formula (m : ℕ) (μ : ℂ) (hh : 0 ≤ H) (hu : H < 1) :
    let R : ℝ := H*(1-‖μ‖^2)/meanDen μ H
    let A : ℝ := 1-2*H*μ.re+H^2
    meanCenter m μ H = (m:ℂ)*(((μ-(H:ℂ))/(A:ℂ))+(R:ℂ)) := by
  intro R A
  have hp : 0 < 1-H^2 := by nlinarith
  rw [meanCenter, mul_div_assoc, add_div]
  congr 2
  · rw [meanDen,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    exact mul_div_mul_left _ _ (by simpa only [Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr hp.ne')
  · unfold R; rw [Complex.ofReal_div]

theorem schur_bound (hd : d.Inside r)
    (hh : val h₀ ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000)
    (hj : val j ≤ |(primitiveMean r.a r.w).im|) (hJ : |(primitiveMean r.a r.w).im| ≤ val J) :
    ‖partsD r.a r.w 0 H‖ ≤ m*val (d.schur h₀ h j J) := by
  let μ := primitiveMean r.a r.w
  let A := 1-2*H*μ.re+H^2
  let R := H*(1-‖μ‖^2)/meanDen μ H
  let C := (μ-(H:ℂ))/(A:ℂ)+(R:ℂ)
  have hx := (vnonneg _).trans hh
  have hx' := hh'.trans_lt ((val_limit hu).trans_lt (by norm_num : (1:ℝ)/5 < 1))
  have hp := delta_pos (h₀ := h₀) hd hu
  have ha : Δ d h₀ h ≤ A := delta_le hd hh hh' hu
  have ha' := hp.trans_le ha
  have hr : R ≤ val (d.rad h₀ h j) := rad_upper hd hh hh' hu hj
  have hr₀ : 0 ≤ R := by
    have hμ : ‖μ‖ ≤ 1 := hd.norm.trans (by norm_num)
    have he : 0 ≤ 1-‖μ‖^2 := by nlinarith [norm_nonneg μ]
    exact div_nonneg (mul_nonneg hx he) (meanDen_pos hμ hx hx').le
  have hi := partsD_mean_disk r.positive_degree r.closed hx hx'
  rw [center_formula _ _ hx hx',meanRadius,mul_div_assoc (m:ℝ)] at hi
  have hi' : ‖partsD r.a r.w 0 H-(m:ℂ)*C‖ ≤ m*R := hi
  have hi'' := (norm_sub_norm_le (partsD r.a r.w 0 H) ((m:ℂ)*C)).trans hi'
  rw [norm_mul,Complex.norm_natCast] at hi''
  rw [schur]
  rw [vadd, mul_add,add_comm]
  refine le_trans (sub_le_iff_le_add.mp hi'') (add_le_add
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hyp_norm ?_ ?_) (Nat.cast_nonneg _)))
  · unfold C
    rw [Complex.add_re, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_re, vmax, vadd _ (d.rad h₀ h j)]
    apply abs_le.mpr
    constructor
    · have he : H-μ.re ≤ val h-val d.l := sub_le_sub hh' hd.l
      have hw := sub_over h d.l _ (den_pos (h₀ := h₀) hd hu)
      have hc := (div_le_div_of_nonneg_right he hp.le).trans hw
      have hm := (div_le_iff₀ hp).mp hc
      have ht := hm.trans (mul_le_mul_of_nonneg_left ha (vnonneg _))
      have ht' := (div_le_iff₀ ha').mpr ht
      apply le_trans (neg_le_neg (le_max_left _ _))
      rw [← neg_sub H,neg_div]
      linarith only [ht',hr₀]
    · have he : μ.re-H ≤ val d.r-val h₀ := sub_le_sub hd.re hh
      have hw := sub_over d.r h₀ _ (den_pos (h₀ := h₀) hd hu)
      have hc := (div_le_div_of_nonneg_right he hp.le).trans hw
      have hm := (div_le_iff₀ hp).mp hc
      have ht := hm.trans (mul_le_mul_of_nonneg_left ha (vnonneg _))
      exact le_trans (add_le_add ((div_le_iff₀ ha').mpr ht) hr) (le_max_right _ _)
  · unfold C
    rw [Complex.add_im, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im,
      Complex.ofReal_im, sub_zero,add_zero,abs_div,abs_of_pos ha']
    have hw := sub_over J 0 _ (den_pos (h₀ := h₀) hd hu)
    rw [show val 0=0 by simp [val],sub_zero,Nat.sub_zero] at hw
    exact (div_le_div₀ (vnonneg _) hJ hp ha).trans hw

end
end Borcea.Central.Box
