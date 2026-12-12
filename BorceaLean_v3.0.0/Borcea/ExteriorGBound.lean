import Borcea.ExRad
import Borcea.ExteriorLogSplit
import Borcea.ExteriorLog
import Borcea.ExteriorB
import Borcea.ExteriorGCode

/-! Real interval estimates for one exterior box. -/
namespace Borcea.Exterior
open Real
noncomputable section

namespace Box

variable {x y Y t T s α L U B₀ B₁ : ℝ}

theorem split (hy : 0 ≤ y) (hlo : y ≤ x) (hhi : x ≤ Y)
    (_ht : 0 ≤ t) (htlo : t ≤ s) (hthi : s ≤ T) (hT : T ≤ 1/2)
    (hs : 0 < s) (h : T*Y < 1) :
    3*y^2/(24+8*(1-t)*Y-3*t*y^2) + 27*y^2/(72+56*(1-t)*Y-45*t*y^2) ≤
      base s x := by
  have hx := hy.trans hlo
  have hx' := (mul_le_mul hthi hhi hx (hs.le.trans hthi)).trans_lt h
  have h₁ : (1-s)*x ≤ (1-t)*Y := mul_le_mul (sub_le_sub_left htlo _) hhi hx (by linarith)
  have h₂ : t*y^2 ≤ s*x^2 := by gcongr
  have h₃ := mul_le_mul_of_nonneg_right hx'.le hx
  have h₄ : 0 < 24+8*(1-s)*x-3*s*x^2 := by linarith
  have h₅ : 0 < 72+56*(1-s)*x-45*s*x^2 := by linarith
  refine le_trans ?_ (splitlog hs hx hx')
  apply add_le_add
  · refine (div_le_div_of_nonneg_left (by positivity) h₄ (by linarith only [h₁,h₂])).trans ?_
    gcongr
  · refine (div_le_div_of_nonneg_left (by positivity) h₅ (by linarith only [h₁,h₂])).trans ?_
    gcongr

theorem uv (hy : 0 ≤ y) (hlo : y ≤ x) (hhi : x ≤ Y)
    (ht : 0 ≤ t) (htlo : t ≤ s) (hthi : s ≤ T)
    (hs : 0 < s) (h : T*Y < 1) (hb : B₀ ≤ b t y) (hB : b T Y ≤ B₁) :
    y*(1-Y*T)/(1+Y)^2 ≤ u s x ∧ v s x ≤ T*(B₁-Y/(1+Y)) ∧
    2*B₀-Y/(1-Y*T) ≤ 2*b s x-k s x := by
  have hx := hy.trans hlo
  have hY := hx.trans hhi
  have hT := hs.le.trans hthi
  have hx' := (mul_le_mul hthi hhi hx hT).trans_lt h
  have hp : 0 < 1-s*x := sub_pos.mpr hx'
  have h₁ : 0 < 1-Y*T := by linarith
  have h₂ : 1-Y*T ≤ 1-s*x := by linarith only [mul_le_mul hthi hhi hx hT]
  have h₃ : 1+k s x*(1+s) = (1+x)/(1-s*x) := by unfold k; simp only [div_eq_mul_inv]; linear_combination -(mul_inv_cancel₀ hp.ne')
  refine ⟨?_,?_,?_⟩
  · rw [u,h₃,show k s x/((1+x)/(1-s*x))^2 = x*(1-s*x)/(1+x)^2 by
      unfold k; field_simp [hp.ne']]
    gcongr
  · have h₄ := (b_mono hs.le hthi hx hhi h).2
    have h₅ := (b_mono hs.le le_rfl (by norm_num : (0:ℝ) ≤ 0) hx hx').2
    simp [b,k] at h₅
    rw [v,h₃,show k s x/((1+x)/(1-s*x)) = x/(1+x) by rw [k, div_div_eq_mul_div, div_mul_cancel₀ _ hp.ne']]
    apply mul_le_mul hthi (h₄.trans (sub_le_sub_right hB _)) _ hT
    exact sub_nonneg.mpr h₅
  · have h₄ := hb.trans (b_mono ht htlo hy hlo hx').1
    unfold k
    gcongr

theorem signed {w W : ℝ} (hl : 0 ≤ L) (hlo : L ≤ α) (hhi : α ≤ U) (hw : w ≤ W) :
    min (w*L) (w*U) ≤ α*W := by
  rw [mul_comm α]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (hl.trans hlo))
  rcases le_total 0 w with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi h)

end Box
end
end Borcea.Exterior
namespace Borcea.Exterior
noncomputable section
open Real

theorem G_nonneg (y Y t T b B : ℚ) : 0 ≤ G y Y t T b B := by
  have hp : 0 ≤ Gtail y T := by
    unfold Gtail
    split_ifs <;> linarith
  unfold G
  dsimp only
  split_ifs
  · exact hp
  · exact (hp.trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact hp.trans (le_max_left _ _)

namespace Box

variable {m : ℕ} {r : Residual m} {x : ℝ} {y Y t T L U : ℚ}

private def Good (r : Residual m) (x : ℝ) (g : ℚ) :=
  ‖endpointF9 r.a r.w x‖ ≤ Real.exp (-((m:ℝ)/r.a)*(g:ℝ))

private theorem Good.max {g h : ℚ} (hg : Good r x g) (hh : Good r x h) : Good r x (max g h) := by
  rcases le_total g h with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem good_of_lower {g : ℚ} {z : ℝ} (h : (g:ℝ) ≤ z)
    (hp : ‖endpointF9 r.a r.w x‖ ≤ Real.exp (-((m:ℝ)/r.a)*z)) : Good r x g := by
  have ha := r.pos
  exact hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by
    exact neg_nonpos.mpr (by positivity))))

private theorem tail (hx : 0 ≤ x) (hxa : x ≤ r.a) (hlo : (y:ℝ) ≤ x)
    (hthi : 1/r.a ≤ (T:ℝ)) (hex : 1 ≤ x → ‖endpointF9 r.a r.w x‖ ≤
      Real.exp (-((m:ℝ)/r.a)*((if 1/r.a ≤ 3/10 then 55/100-26/100/x else 1/4)*x))) :
    Good r x (Gtail y T) := by
  unfold Gtail
  split
  next h =>
    have hy : (1:ℝ) ≤ y := by exact_mod_cast h
    have hx' := hy.trans hlo
    have hp : 0 < x := by linarith
    refine good_of_lower ?_ (hex hx')
    have hm : (55/100-26/100/x)*x=55/100*x-26/100 := by field_simp
    split
    next h =>
      have hr : (T:ℝ) ≤ ((3/10:ℚ):ℝ) := by exact_mod_cast h
      push_cast at hr
      rw [if_pos (hthi.trans hr),hm]
      push_cast
      linarith
    next =>
      push_cast
      split <;> linarith
  next =>
    unfold Good
    simpa using primitive_segment_norm r.positive_degree r.pos r.closed r.sum_norm hx hxa

private theorem basic (hx : 0 ≤ x) (hxa : x ≤ r.a) (hy : 0 ≤ (y:ℝ))
    (hlo : (y:ℝ) ≤ x) (hhi : x ≤ (Y:ℝ)) (hthi : 1/r.a ≤ (T:ℝ))
    (hd : (T:ℝ)*Y < 1) (hl : 0 ≤ (L:ℝ)) (hL : (L:ℝ) ≤ r.a*(primitiveMean r.a r.w).re) :
    Good r x (L*y*(1-Y*T)/(1+Y)) := by
  refine good_of_lower ?_ (crude r hx hxa)
  have hp := r.pos
  have hT := (show 0 < 1/r.a by positivity).le.trans hthi
  have hh : 0 < 1-(Y:ℝ)*T := by linarith
  push_cast
  have hd' : 1-(Y:ℝ)*T ≤ 1-1/r.a*x := by linarith only [mul_le_mul hthi hhi hx hT]
  have hA := hl.trans hL
  have hA' := hh.trans_le hd'
  gcongr

private theorem best (ha : 2 ≤ r.a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hlo : (y:ℝ) ≤ x) (hhi : x ≤ (Y:ℝ))
    (ht : 0 ≤ t) (htlo : (t:ℝ) ≤ 1/r.a) (hthi : 1/r.a ≤ (T:ℝ)) (hT : T ≤ 1/2)
    (hd : T*Y < 1) (hl : 0 ≤ (L:ℝ)) (hL : (L:ℝ) ≤ r.a*(primitiveMean r.a r.w).re)
    (hU : r.a*(primitiveMean r.a r.w).re ≤ (U:ℝ))
    (hv : T*(bhi Y T-Y/(1+Y)) ≤ 2*(y*(1-Y*T)/(1+Y)^2)) :
    let w := min (2*blo y t - Y/(1-Y*T)) (y*(1-Y*T)/(1+Y)^2 - T*(bhi Y T-Y/(1+Y)))
    Good r x (Gsplit y Y t + min (w*L) (w*U)) := by
  have hpos := r.pos
  have hs : 0 < 1/r.a := by positivity
  have hT₀ := hs.le.trans hthi
  have hY := hx.trans hhi
  have hty : t*y < 1 := (mul_le_mul (by exact_mod_cast htlo.trans hthi : t ≤ T)
    (by exact_mod_cast hlo.trans hhi : y ≤ Y) hy (by exact_mod_cast hT₀)).trans_lt hd
  have h0 : (T:ℝ)*Y < 1 := by exact_mod_cast hd
  have ht' : (T:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast hT
  push_cast at ht'
  have hy' : (0:ℝ) ≤ y := by exact_mod_cast hy
  have ht'' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have h1 := blo_sound hy ht hty
  have h2 := bhi_sound (by exact_mod_cast hY : 0 ≤ Y) (by exact_mod_cast hT₀ : 0 ≤ T) hd
  obtain ⟨hu,hv',hw⟩ := uv hy' hlo hhi ht'' htlo hthi hs h0 h1 h2
  have hv'' : v (1/r.a) x ≤ 2*u (1/r.a) x := by
    have hl' : (T:ℝ)*((bhi Y T:ℝ) - (Y:ℝ)/(1+Y)) ≤
        2*((y:ℝ)*(1-(Y:ℝ)*T)/(1+Y)^2) := by exact_mod_cast hv
    linarith only [hu,hv',hl']
  have hxa : x < r.a := by
    have hh := (mul_le_mul hthi hhi hx hT₀).trans_lt h0
    rwa [one_div,inv_mul_lt_iff₀ hpos,mul_one] at hh
  intro w
  refine good_of_lower ?_ (mylog r ha hx hxa hv'')
  rw [lower,Rat.cast_add,Rat.cast_min,Rat.cast_mul,Rat.cast_mul]
  apply add_le_add
  · unfold Gsplit
    push_cast
    exact split hy' hlo hhi ht'' htlo hthi ht' hs h0
  · refine signed hl hL hU ?_
    unfold w
    rw [Rat.cast_min]
    push_cast
    exact min_le_min hw (sub_le_sub hu hv')

end Box

open Box in
theorem G_bound {m : ℕ} (r : Residual m) (ha : 2 ≤ r.a)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r.a-(if r.a ≤ 3 then 3/10 else 0))
    {y Y t T b B : ℚ} (hy : 0 ≤ y) (hlo : (y:ℝ) ≤ x) (hhi : x ≤ (Y:ℝ))
    (ht : 0 ≤ t) (htlo : (t:ℝ) ≤ 1/r.a) (hthi : 1/r.a ≤ (T:ℝ)) (hT : T ≤ 1/2)
    (hb : 0 ≤ b) (hblo : (b:ℝ) ≤ r.a*(primitiveMean r.a r.w).re)
    (hbhi : r.a*(primitiveMean r.a r.w).re ≤ (B:ℝ)) :
    ‖endpointF9 r.a r.w x‖ ≤ Real.exp (-((m:ℝ)/r.a)*(G y Y t T b B:ℝ)) := by
  change Good r x (G y Y t T b B)
  have hxa : x ≤ r.a := by split at hx' <;> linarith
  have hg := tail hx hxa hlo hthi (fun hh => extrad r ha hh hx')
  unfold G
  dsimp only
  split
  · exact hg
  next hd =>
    have hd' : T*Y < 1 := by linarith
    have hbb : (0:ℝ) ≤ b := by exact_mod_cast hb
    have hg' := hg.max (basic hx hxa (by exact_mod_cast hy) hlo hhi hthi
      (by exact_mod_cast hd') hbb hblo)
    split
    next hv =>
      exact hg'.max (best ha hx hy hlo hhi ht htlo hthi hT hd' hbb hblo hbhi hv)
    · exact hg'

end
end Borcea.Exterior
