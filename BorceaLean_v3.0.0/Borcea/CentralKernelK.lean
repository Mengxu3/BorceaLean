import Borcea.CentralKernelRound
import Borcea.Kernel

/-! # The weighted and unweighted kernel on a central box -/
namespace Borcea.Central.Box
noncomputable section
variable {m : ℕ} {r : Residual m} {d : Box}

theorem val_limit {h : ℕ} (hh : h ≤ 2000000000) : val h ≤ 1/5 := by
  have he : (h:ℝ) ≤ 2000000000 := by exact_mod_cast hh
  unfold val
  linarith only [he]

theorem t_bound (hd : d.Inside r) : val d.tlo ≤ d.t r ∧ d.t r ≤ 1 := by
  unfold t tlo
  by_cases h : S ≤ d.a
  · rw [if_pos h,if_pos h]
    have ha : 1 ≤ r.a := le_trans (by simpa [S,val] using
      (show (10000000000:ℝ)/10000000000 ≤ val d.a by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        unfold S at h
        exact_mod_cast h)) hd.a
    have hb := r.pos.trans_le hd.b
    have hb' : 0 < (d.b:ℝ) := by unfold val at hb; linarith only [hb]
    refine ⟨le_trans ?_ (one_div_le_one_div_of_le r.pos hd.b |>.trans_eq (by rw [one_div])),
      inv_le_one_of_one_le₀ ha⟩
    have he : ((S*S/d.b:ℕ):ℝ) * d.b ≤ (S:ℝ)*S := by
      exact_mod_cast Nat.div_mul_le_self (S*S) d.b
    rw [le_div_iff₀ hb]
    unfold val S at *
    push_cast at he
    linarith only [he]
  · rw [if_neg h,if_neg h]
    norm_num [val]

theorem thi_bound (hd : d.Inside r) : d.t r ≤ val d.thi := by
  unfold t thi
  split
  · have ha : 0 < d.a := lt_of_lt_of_le (by norm_num) hd.amin
    have ha' : 0 < val d.a := by unfold val; positivity
    rw [← one_div]
    refine (one_div_le_one_div_of_le ha' hd.a).trans (le_trans ?_ (vquo _ _ ha))
    unfold val S
    push_cast
    field_simp
    norm_num
  · exact vnonneg _

private theorem ka_bound (hd : d.Inside r) (h : S ≤ d.a) :
    min 1 (r.a*(primitiveMean r.a r.w).re-1+2*r.a⁻¹) ≤ val d.ka := by
  have hu := thi_bound hd
  rw [t, if_pos h] at hu
  rw [ka,if_pos h,vmin]
  apply min_le_min (by norm_num [val,S])
  have hp := mul_le_mul hd.b hd.re ((vnonneg _).trans hd.l) ((r.pos.trans_le hd.b).le)
  have he : val d.b*val d.r ≤ val (d.b*d.r/S+1) := by
    refine le_trans ?_ (vquo _ _ (by decide : 0 < S))
    unfold val S
    push_cast
    exact le_of_eq (by ring)
  have ht := sub_cast_upper (d.b*d.r/S+1+2*d.thi) S
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ht
  change _- (10000000000:ℝ) ≤ _ at ht
  unfold val at *
  linarith only [hu,hp,he,ht]

theorem square_sub {h : ℕ} (hh : h < S) : h*h < S*S :=
  Nat.mul_self_lt_mul_self hh

theorem scaled_sub {h : ℕ} (hh : h < S) :
    ((S*S-h*h:ℕ):ℝ) = 10000000000^2*(1-val h^2) := by
  rw [Nat.cast_sub (square_sub hh).le]
  unfold S val
  push_cast
  ring

private theorem K_formula {h y : ℕ} (hh : h < S) (hy : y < S) :
    val d.joint*(1+val y*val h+(val y+val h)*val d.ka) /
    ((1-val y^2)*(1-val h^2)) ≤ val (d.K h y) := by
  have hp := Nat.sub_pos_of_lt (square_sub hh)
  have hq := Nat.sub_pos_of_lt (square_sub hy)
  refine le_trans ?_ (vquo _ _ (Nat.mul_pos hp hq))
  rw [Nat.cast_mul (S*S-h*h) _, scaled_sub hh, scaled_sub hy]
  rw [Nat.cast_mul, Nat.cast_mul (S*S), Nat.cast_add, Nat.cast_add, Nat.cast_mul (y+h),
    Nat.cast_add, Nat.cast_mul y]
  rw [show (y:ℝ)=10000000000*val y by unfold val;ring,
    show (h:ℝ)=10000000000*val h by unfold val;ring,
    show (d.ka:ℝ)=10000000000*val d.ka by unfold val;ring,
    show (d.joint:ℝ)=10000000000*val d.joint by unfold val;ring]
  norm_num [S]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

theorem K_bound (hd : d.Inside r) {h y : ℕ} {H x : ℝ}
    (hh : 0 ≤ H) (hh' : H ≤ val h) (hu : h ≤ 2000000000)
    (hx : 0 ≤ x) (hy : x ≤ val y) (hy' : y ≤ 8000000000) :
    partsK r.a r.w (d.t r) H x ≤ m*val (d.K h y) := by
  have h₁ : val h < 1 := (val_limit hu).trans_lt (by norm_num)
  have y₁ : val y < 1 := by
    have he : (y:ℝ) ≤ 8000000000 := by exact_mod_cast hy'
    unfold val
    linarith only [he]
  have h₂ : h < S := lt_of_le_of_lt hu (by decide)
  have y₂ : y < S := lt_of_le_of_lt hy' (by decide)
  have hs : 0 < 1-val h^2 := by nlinarith only [h₁,vnonneg h]
  have ys : 0 < 1-val y^2 := by nlinarith only [y₁,vnonneg y]
  have hm := Nat.cast_nonneg (α := ℝ) m
  let B := 1+val y*val h+(val y+val h)*val d.ka
  have hB : 0 ≤ B := by
    have := vnonneg y
    have := vnonneg h
    have := vnonneg d.ka
    unfold B
    positivity
  have hJ := vnonneg d.joint
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (K_formula h₂ y₂) hm)
  rw [← mul_div_assoc]
  have hden : (1-val y^2)*(1-val h^2) ≤ (1-x^2)*(1-H^2) := by
    apply mul_le_mul _ _ hs.le (by nlinarith only [ys,hx,hy])
    · gcongr
    · gcongr
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (mul_nonneg hm (mul_nonneg hJ hB)) (mul_pos ys hs) hden)
  have hcomp (b : ℝ) (hb : b ≤ val d.ka) : 1+x*H+(x+H)*b ≤ B :=
    add_le_add (add_le_add le_rfl (mul_le_mul hy hh' hh (vnonneg _)))
      ((mul_le_mul_of_nonneg_left hb (add_nonneg hx hh)).trans
        (mul_le_mul_of_nonneg_right (add_le_add hy hh') (vnonneg _)))
  by_cases ht : S ≤ d.a
  · rw [t,if_pos ht]
    refine (partsK_inv r.positive_degree r.pos r.closed r.sum_norm hx (hy.trans_lt y₁)
      hh (hh'.trans_lt h₁)).trans (div_le_div_of_nonneg_right ?_ ((mul_pos ys hs).le.trans hden))
    have ht' : r.a⁻¹ ≤ val d.joint := by
      rw [joint,if_pos ht]
      simpa only [t,if_pos ht] using thi_bound hd
    rw [mul_comm r.a⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm
    exact (mul_le_mul_of_nonneg_left (hcomp _ (ka_bound hd ht)) (inv_nonneg.mpr r.pos.le)).trans
      (mul_le_mul_of_nonneg_right ht' hB)
  · rw [t,if_neg ht]
    refine (partsK_zero r.positive_degree r.closed hx (hy.trans_lt y₁) hh
      (hh'.trans_lt h₁)).trans (div_le_div_of_nonneg_right ?_ ((mul_pos ys hs).le.trans hden))
    rw [show val d.joint = 1 by rw [joint,if_neg ht];norm_num [val,S], one_mul]
    exact mul_le_mul_of_nonneg_left (hcomp _ (by rw [ka,if_neg ht];exact hd.re)) hm

end
end Borcea.Central.Box
