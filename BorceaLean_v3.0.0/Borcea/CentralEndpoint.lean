import Borcea.CentralEndpointCode
import Borcea.AffineProduct
import Borcea.CentralEncloses
import Borcea.CentralExp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Correctness of the endpoint and derivative tests -/
namespace Borcea.Central.Box
open Borcea.Affine Real

variable {d : Box} {m j : ℕ} {r : Residual m} {c : Certified}

private theorem read_eq (x : ℕ) : Affine.read x = val (x*1000) := by
  simp only [Affine.read, val, A]
  push_cast
  ring

private theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem roundUp (x : ℕ) :
    (x:ℝ) ≤ ((x / A + 1 : ℕ):ℝ)*10000000 := by
  exact_mod_cast (show x ≤ (x/A+1)*10000000 by unfold A; omega)

private theorem roundDown (x : ℕ) :
    ((x / A : ℕ):ℝ)*10000000 ≤ (x:ℝ) := by
  exact_mod_cast (show (x/A)*10000000 ≤ x by unfold A; omega)

private theorem admissible_ok (hd : d.Encloses r) (hc : d.admissible c = true) :
    c.row.n ≤ m+1 ∧ r.a ≤ Affine.read c.row.B := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [read_eq]
  exact ⟨le_trans hc.1 (Nat.add_le_add_right hd.M 1), hd.b.trans (val_mono hc.2)⟩

set_option maxHeartbeats 600000 in
private theorem cap_ok {k : ℕ} (hc : d.fits c j k = true) :
    exp (c.row.exponent ((k:ℝ)+1) (val d.a) (val d.r) (val j)) ≤
      val (d.cap c j k) := by
  apply expUp_bound (of_decide_eq_true hc)
  have hp := roundUp ((k+1)*d.gain c + c.row.x*d.a + 3*A*S)
  have hn := roundDown ((k+1)*d.loss c j + c.row.t*d.a + (c.row.L+c.row.u)*S)
  change _ ≤ (d.plus c k:ℝ)*10000000 at hp
  change (d.minus c j k:ℝ)*10000000 ≤ _ at hn
  unfold Row.exponent Row.rate val Affine.read
  unfold gain at hp
  unfold loss at hn
  simp only [A,S] at hp hn ⊢
  push_cast at hp hn ⊢
  linarith only [hp,hn]

private theorem rate_eq (d : Box) (c : Certified) (j : ℕ) :
    c.row.rate (val d.a) (val d.r) (val j)*100000000000000000 =
      (d.gain c:ℝ)-d.loss c j := by
  simp only [Row.rate,val,Affine.read,gain,loss,A,S]
  push_cast
  ring

private theorem deg_ok (hd : d.Encloses r) (c : Certified) (j : ℕ) :
    ((m:ℝ)+1)*c.row.rate (val d.a) (val d.r) (val j) ≤
      ((d.deg c j:ℝ)+1)*c.row.rate (val d.a) (val d.r) (val j) := by
  unfold deg
  split_ifs with h
  · have h' : (d.gain c:ℝ) ≤ d.loss c j := by exact_mod_cast h
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.add_le_add_right hd.M 1)
      (by linarith only [h',rate_eq d c j])
  · have h' : (d.loss c j:ℝ) ≤ d.gain c := by exact_mod_cast (not_le.mp h).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hd.N 1)
      (by linarith only [h',rate_eq d c j])

private theorem mul_val {x y : ℕ} (h : y ≤ x) (z : ℕ) :
    (val x-val y)*val z ≤ val ((x-y)*z/S+1) := by
  have hu : (((x-y)*z:ℕ):ℝ) ≤ ((((x-y)*z/S+1:ℕ):ℝ))*10000000000 := by
    exact_mod_cast (show (x-y)*z ≤ ((x-y)*z/S+1)*10000000000 by
      generalize ((x-y)*z) = t
      unfold S
      omega)
  rw [Nat.cast_mul,Nat.cast_sub h,sub_mul] at hu
  unfold val
  linarith only [hu]

theorem ep_bound_of (hd : d.Encloses r) {j : ℕ} {e : Ep}
    (hj : val j ≤ |(primitiveMean r.a r.w).im|) (he : d.epOK e j = true) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (val e.z:ℂ)‖ ≤
      val (d.ep e j) := by
  cases e with
  | none =>
    have hh := (primitive_origin_bound r.positive_degree r.pos.le r.budget r.closed).trans
      (min_le_left _ _)
    norm_num [ep,Ep.z,S,val]
    exact hh
  | some c =>
    simp only [epOK, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨hc,hz⟩,ha⟩,hf⟩ := he
    obtain ⟨hn,hB⟩ := admissible_ok hd hc
    have hza := (val_mono ha).trans hd.a
    have hzb := hza.trans hd.b
    have hb : c.row.z₁*1000 ≤ d.b := by
      exact_mod_cast ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<10000000000)).mp hzb)
    refine (c.sound.box_endpoint r hn hB (z := val (c.row.z₁*1000))
      (by rw [read_eq]; exact val_mono (Nat.mul_le_mul_right _ hz))
      (read_eq _).ge hza hd.a hd.b hd.re hj (deg_ok hd c j)).trans ?_
    exact (mul_le_mul_of_nonneg_left (cap_ok hf) (sub_nonneg.mpr hzb)).trans
      (mul_val hb _)

theorem ep_bound (hd : d.Inside r) {j : ℕ} {e : Ep}
    (hj : val j ≤ |(primitiveMean r.a r.w).im|) (he : d.epOK e j = true) :
    endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (val e.z:ℂ)‖ ≤
      val (d.ep e j) := ep_bound_of hd.encloses hj he

private theorem drop_ok {k : ℕ} (he : d.dropOK c k = true) :
    exp (c.row.exponent ((k:ℝ)+1) (val d.a) (val d.r) (val 0)) < (k:ℝ)+1 := by
  simp only [dropOK, Bool.and_eq_true, decide_eq_true_eq] at he
  apply lt_of_le_of_lt (cap_ok he.1)
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<10000000000)).mpr
  exact_mod_cast he.2

private theorem exp_between {x y z r b : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : exp (x*r-b) < x) (hz : exp (z*r-b) < z) : exp (y*r-b) < y := by
  rcases hxy.eq_or_lt with h|h
  · rwa [← h]
  rcases hyz.eq_or_lt with h'|h'
  · rwa [h']
  let t := (z-y)/(z-x)
  let u := (y-x)/(z-x)
  have hzx := sub_pos.mpr (h.trans h')
  have ht : 0 < t := div_pos (sub_pos.mpr h') hzx
  have hu : 0 < u := div_pos (sub_pos.mpr h) hzx
  have htu : t+u=1 := by
    unfold t u
    rw [← add_div, sub_add_sub_cancel, div_self hzx.ne']
  have hmid : t*x+u*z = y := by
    unfold t u
    field_simp
    ring
  have hcv := convexOn_exp.2 (Set.mem_univ (x*r-b)) (Set.mem_univ (z*r-b)) ht.le hu.le htu
  simp only [smul_eq_mul] at hcv
  rw [show t*(x*r-b)+u*(z*r-b) = y*r-b by
      linear_combination r*hmid - b*htu] at hcv
  exact hcv.trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hx ht)
    (mul_lt_mul_of_pos_left hz hu)).trans_eq hmid)

theorem tilt_sound (hinside : d.Inside r) {e : Ep} (he : d.tilt e = true) : False := by
  have hd := hinside.encloses
  cases e with
  | none => simp [tilt] at he
  | some c =>
    simp only [tilt,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hc,hz⟩,hz'⟩,hM⟩,hN⟩ := he
    obtain ⟨hn,hB⟩ := admissible_ok hd hc
    have ht := c.sound.box_derivative r hn hB
      (by rw [read_eq]; exact (val_mono hz).trans hd.a)
      (by rw [read_eq]; exact hd.b.trans (val_mono hz'))
      (N := (m:ℝ)+1) hd.a hd.re (j := val 0)
      (by simpa only [val,Nat.cast_zero,zero_div] using abs_nonneg (primitiveMean r.a r.w).im)
      le_rfl
    have hu := (Real.log_le_iff_le_exp (by positivity)).mp ht
    have hM' := drop_ok hM
    have hN' := drop_ok hN
    unfold Row.exponent at hu hM' hN'
    simp only [sub_sub] at hu hM' hN'
    exact (exp_between (by exact_mod_cast Nat.add_le_add_right hd.M 1)
      (by exact_mod_cast Nat.add_le_add_right hd.N 1) hM' hN').not_ge hu

end Borcea.Central.Box
