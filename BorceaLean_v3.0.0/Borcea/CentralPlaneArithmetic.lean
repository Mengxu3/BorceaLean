import Borcea.CentralPlaneBoundCode
import Borcea.CentralPlane
import Borcea.CentralEncloses
import Borcea.CentralNodes
import Borcea.CentralRadialRound
import Borcea.CentralExp

/-! # Transfer of the integer plane bounds to the analytic product -/
namespace Borcea.Central.Box
variable {m : ℕ} {r : Residual m} {d : Box} {x : ℝ}

theorem bound_zero (r : Residual m) (hx : 0 ≤ x) (ha : x ≤ r.a) : Bound r x 0 := by
  simpa only [Bound,mul_zero,Real.exp_zero] using
    primitive_segment_norm r.positive_degree r.pos r.closed r.sum_norm hx ha

private theorem toNat_cancel (x : ℤ) :
    (x.toNat:ℝ)-((-x).toNat:ℝ) = (x:ℝ) := by
  have hh : (x.toNat:ℤ)-((-x).toNat:ℤ) = x := by omega
  exact_mod_cast hh

private theorem plane_exp (p : Plane) (hp : p.expPos ≤ p.expNeg + 320000000000) :
    Real.exp ((p.v:ℝ)/100000000+|(p.u:ℝ)/100000000|-(p.c:ℝ)/100000000) ≤
      val (expUp p.expPos p.expNeg) := by
  apply expUp_bound hp
  unfold Plane.expPos Plane.expNeg
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<100000000)]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Nat.cast_ofNat]
  linarith only [toNat_cancel p.c]

private theorem offset_bound (hd : d.Encloses r) (p : Plane) :
    |r.a - (p.A:ℝ)/100| ≤ val (d.offset p) := by
  unfold offset
  rw [vmax,abs_le]
  have h₁ := sub_cast_upper d.b (p.A*100000000)
  have h₂ := sub_cast_upper (p.A*100000000) d.a
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂
  constructor
  · apply neg_le.mpr
    refine le_max_of_le_right ?_
    have ha := hd.a
    unfold val at ha ⊢
    linarith only [h₂,ha]
  · refine le_max_of_le_left ?_
    have ha := hd.b
    unfold val at ha ⊢
    linarith only [h₁,ha]

private theorem plane_low (hd : d.Encloses r) (p : Plane) :
    ((d.credit p:ℝ)-d.debit p)/10000000000/10000000000 ≤
      -(p.c:ℝ)/100000000 - (p.u:ℝ)/100000000*(primitiveMean r.a r.w).re -
      (p.v:ℝ)/100000000*val (d.offset p) := by
  have h₁ := mul_le_mul_of_nonneg_left hd.l (Nat.cast_nonneg (α:=ℝ) (-p.u).toNat)
  have h₂ := mul_le_mul_of_nonneg_left hd.re (Nat.cast_nonneg (α:=ℝ) p.u.toNat)
  unfold credit debit S
  unfold val at h₁ h₂ ⊢
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [h₁,h₂,toNat_cancel p.c,
    congrArg (· * (primitiveMean r.a r.w).re) (toNat_cancel p.u)]

private theorem plane_floor (hd : d.Encloses r) (p : Plane) (hp : p.Good)
    (hx : 0 ≤ x) (ha : x ≤ r.a) {δ : ℕ} (hδ : |x-(p.Y:ℝ)/100| ≤ val δ)
    {u : ℕ} (hu : val δ*Real.exp ((p.v:ℝ)/100000000+|(p.u:ℝ)/100000000|-
      (p.c:ℝ)/100000000) ≤ val u/10000000000) :
    Bound r x (val ((d.credit p-(d.debit p+u))/S)) := by
  by_cases h : d.debit p+u ≤ d.credit p
  · apply (row r hp hδ le_rfl (offset_bound hd p)).weaken
    refine (rad_floor _ _ (by decide : 0 < S)).trans ?_
    rw [Nat.cast_sub h,Nat.cast_add]
    simp only [S,Nat.cast_ofNat]
    have ht := plane_low hd p
    unfold val at hu ht ⊢
    linarith only [hu,ht]
  · rw [Nat.sub_eq_zero_of_le (not_le.mp h).le,Nat.zero_div]
    simpa only [val,Nat.cast_zero,zero_div] using bound_zero r hx ha

set_option maxRecDepth 4000 in
theorem planeBound_of (hd : d.Encloses r) (p : Support) (hgood : p.p.Good)
    {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ r.a) {δ : ℕ}
    (hδ : |x-(p.p.Y:ℝ)/100| ≤ val δ) : Bound r x (val (d.planeBound p δ)) := by
  simp only [planeBound]
  split_ifs with h h'
  · subst δ
    rw [← Nat.add_zero (d.debit p.p)]
    exact plane_floor hd p.p hgood hx ha hδ (u := 0) (by simp [val])
  · refine plane_floor hd p.p hgood hx ha hδ ?_
    refine (mul_le_mul_of_nonneg_left (plane_exp _ h') (vnonneg _)).trans_eq ?_
    unfold val
    rw [Nat.cast_mul]
    ring
  · simpa only [val,Nat.cast_zero,zero_div] using bound_zero r hx ha

theorem ratioBound_of (hd : d.Inside r) (p : Support) (hgood : p.p.Good)
    {x : ℝ} {X : ℕ} (hx : val X ≤ x) (hy : x ≤ val (p.p.Y*100000000))
    (hp : 0 < p.p.Y) (hu : p.p.Y ≤ 80) (ha : p.p.Y*100000000 ≤ d.a) :
    Bound r x (val (d.ratio p X)*x^2) := by
  let T := p.p.Y*100000000
  have hx0 := (vnonneg X).trans hx
  have hta : val T ≤ r.a := le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)) hd.a
  have ht : 0 < T := by unfold T; positivity
  have ht' : T < S := by unfold T S; omega
  have hv : 0 < val T := by unfold val; positivity
  have hv' : val T < 1 := by
    apply (div_lt_one (by norm_num : (0:ℝ)<10000000000)).mpr
    exact_mod_cast ht'
  have hxt : X ≤ T := by
    exact_mod_cast (div_le_div_iff_of_pos_right
      (by norm_num : (0:ℝ)<10000000000)).mp (hx.trans hy)
  have hb := planeBound_of hd.encloses p hgood hv.le hta (δ:=0) (by
    have he : val T = (p.p.Y:ℝ)/100 := by unfold val T; push_cast; ring
    rw [he,sub_self,abs_zero]; exact vnonneg _)
  let P := d.planeBound p 0*S^2/(T*T)
  let Q := (T-X)*S/(S-T)+1
  have hP : val P*(val T)^2 ≤ val (d.planeBound p 0) := by
    refine (mul_le_mul_of_nonneg_right
      (rad_floor _ (T*T) (by positivity)) (sq_nonneg (val T))).trans_eq ?_
    unfold val S
    push_cast
    field_simp
    ring
  have hQ : (val T-x)/(1-val T) ≤ val Q := by
    refine (div_le_div_of_nonneg_right (sub_le_sub_left hx _) (by linarith)).trans ?_
    refine le_trans ?_ (vquo _ _ (Nat.sub_pos_of_lt ht'))
    rw [Nat.cast_sub ht'.le,Nat.cast_mul,Nat.cast_sub hxt]
    have hp' : (0:ℝ) < (S:ℝ)-T := sub_pos.mpr (by exact_mod_cast ht')
    rw [show 1-val T = ((S:ℝ)-T)/10000000000 by norm_num [val,S]; ring]
    unfold val
    field_simp
    norm_num [S]
    linarith
  change Bound r x (val (P-Q)*x^2)
  rcases le_total Q P with h|h
  · apply (node_ratio r hx0 hy hv' (hb.weaken hP) hv).weaken
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold val at *
    rw [Nat.cast_sub h,sub_div]
    exact sub_le_sub_left hQ _
  · rw [Nat.sub_eq_zero_of_le h,show val 0 = 0 by simp [val],zero_mul]
    exact bound_zero r hx0 (hy.trans hta)

end Borcea.Central.Box
