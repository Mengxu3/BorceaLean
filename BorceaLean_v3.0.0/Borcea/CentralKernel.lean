import Borcea.CentralKernelDisk

/-! # The central prefactor including the term t/m -/
namespace Borcea.Central.Box
noncomputable section

variable {m : ℕ} {r : Residual m} {d : Box} {h₀ h j J : ℕ} {H : ℝ}

private theorem simple_bound (hd : d.Inside r)
    (hh : 0 ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000)
    (hJ : |(primitiveMean r.a r.w).im| ≤ val J) :
    ‖partsD r.a r.w 0 H‖ ≤ m*val (d.simple h J) := by
  have hp := (val_limit hu).trans_lt (by norm_num : (1:ℝ)/5 < 1)
  have he := partsD_bound r.positive_degree r.closed hh (hh'.trans_lt hp) (t := 0)
    le_rfl (by norm_num)
  rw [zero_mul,sub_zero,one_mul,zero_add] at he
  rw [simple,vadd,vmin]
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add (le_min ?_ ?_) ?_) (Nat.cast_nonneg _))
  · exact hd.norm.trans (by norm_num [val])
  · apply hyp_norm _ hJ
    rw [abs_of_nonneg ((vnonneg _).trans hd.l)]
    exact hd.re
  · have hh₁ : h < S := lt_of_le_of_lt hu (by decide)
    refine (div_le_div₀ (vnonneg _) hh' (sub_pos.mpr hp) (sub_le_sub_left hh' _)).trans
      (le_trans ?_ (vquo _ _ (Nat.sub_pos_of_lt hh₁)))
    rw [Nat.cast_mul,Nat.cast_sub hh₁.le]
    rw [show (h:ℝ) = 10000000000 * val h by unfold val;ring]
    norm_num [S]
    rw [show (10000000000:ℝ)-10000000000*val h=10000000000*(1-val h) by ring]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

private theorem scaled_bound {u : ℕ} (ht : val d.tlo ≤ d.t r)
    (hh : val h₀ ≤ H) :
    (1-d.t r*H)*val u ≤ val ((S*S-d.tlo*h₀)*u/(S*S)+1) := by
  have he := mul_le_mul ht hh (vnonneg _) ((vnonneg _).trans ht)
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (vnonneg _))
    (le_trans ?_ (vquo _ _ (by decide : 0 < S*S)))
  rw [Nat.cast_mul, Nat.cast_mul S S]
  have hs := sub_cast_upper (S*S) (d.tlo*h₀)
  rw [Nat.cast_mul, Nat.cast_mul] at hs
  have he' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) u)
  unfold val S at *
  push_cast at he' ⊢
  linarith only [he']

private theorem extra_bound (hd : d.Inside r) : d.t r ≤ (m:ℝ)*val (d.thi/d.M+1) := by
  have hm := lt_of_lt_of_le (by decide : 0 < 31) hd.lower
  have hm' : 0 < (d.M:ℝ) := by exact_mod_cast hm
  refine (thi_bound hd).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (show (d.M:ℝ) ≤ m by exact_mod_cast hd.M) (vnonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vquo _ _ hm) hm'.le)
  rw [← mul_div_assoc, mul_div_cancel₀ _ hm'.ne']

theorem D_bound (hd : d.Inside r) {h₀ h j J : ℕ} {H : ℝ}
    (hh : val h₀ ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000)
    (hj : val j ≤ |(primitiveMean r.a r.w).im|) (hJ : |(primitiveMean r.a r.w).im| ≤ val J) :
    ‖partsD r.a r.w (d.t r) H‖ ≤ m*val (d.D h₀ h j J) := by
  have h₀' := (vnonneg _).trans hh
  obtain ⟨ht,ht'⟩ := t_bound hd
  have ht₀ := (vnonneg _).trans ht
  have hth : d.t r*H ≤ 1 := mul_le_one₀ ht' h₀'
    (hh'.trans ((val_limit hu).trans (by norm_num)))
  let u := min (d.simple h J) (d.schur h₀ h j J)
  have hv : ‖partsD r.a r.w 0 H‖ ≤ m*val u := by
    unfold u
    rw [vmin,mul_min_of_nonneg _ _ (Nat.cast_nonneg m)]
    exact le_min (simple_bound hd h₀' hh' hu hJ) (schur_bound hd hh hh' hu hj hJ)
  have hml : partsD r.a r.w (d.t r) H =
      (d.t r:ℂ)+(1-(d.t r:ℂ)*(H:ℂ))*partsD r.a r.w 0 H := by simp [partsD]
  rw [hml,D]
  rw [vadd,mul_add,add_comm _ ((m:ℝ)*_)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_of_nonneg ht₀]
    exact extra_bound hd
  · rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hth)]
    refine (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hth)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scaled_bound ht hh) (Nat.cast_nonneg _)

end
end Borcea.Central.Box
