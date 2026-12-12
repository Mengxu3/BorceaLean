import Borcea.TurnGeometry
import Borcea.AffineRotated
import Borcea.CentralExp

/-! The affine endpoint certificate on the perpendicular line.
The exponent decreases with the radius and with the absolute imaginary
part of the mean. It increases with the real part of the mean. -/
namespace Borcea.Seven.Turn.Dir
open Central Affine
noncomputable section

variable {v : Dir} {m : ℕ} {d : Region} {r : Residual m}

private def exponent (v : Dir) (p : Row) (n a u i : ℝ) :=
  read p.t*(n+1-a) + a*read p.x*v.sin + n*(read p.L-2) - (read p.u-1)*v.sin -
    (n+1)*read p.x*((a-u)*v.sin+i*v.cos)

private theorem exponent_bounds (v : Dir) (p : Row) (hd : d.Fits r) :
    v.exponent p m r.a (primitiveMean r.a r.w).re |(primitiveMean r.a r.w).im| ≤
      v.exponent p d.M (rd d.a) (rd d.r) (rd d.i) := by
  rw [hd.M]
  have h1 := mul_le_mul_of_nonneg_left hd.a (read_nonneg p.t)
  have hs := v.sin_nonneg
  have hc := v.cos_nonneg
  have hx := read_nonneg p.x
  have h2 := mul_le_mul_of_nonneg_left hd.a
    (show 0 ≤ (m:ℝ)*read p.x*v.sin by positivity)
  have h3 := mul_le_mul_of_nonneg_left hd.re
    (show 0 ≤ ((m:ℝ)+1)*read p.x*v.sin by positivity)
  have h4 := mul_le_mul_of_nonneg_left hd.i
    (show 0 ≤ ((m:ℝ)+1)*read p.x*v.cos by positivity)
  unfold exponent rd
  unfold val at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

private theorem round_up (x y : ℕ) (hy : 0 < y) : (x:ℝ) ≤ ((x/y+1:ℕ):ℝ)*y := by
  exact_mod_cast (Nat.lt_mul_div_succ x hy).le.trans_eq (Nat.mul_comm _ _)

private theorem round_down (x y : ℕ) : ((x/y:ℕ):ℝ)*y ≤ (x:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self x y

set_option maxHeartbeats 600000 in
private theorem exponent_round (hv : v.Good) (p : Row) (d : Region) :
    v.exponent p d.M (rd d.a) (rd d.r) (rd d.i) ≤
      ((v.positive d p:ℝ)-v.negative d p)/10000000000 := by
  have hD := hv.D
  have hr : 0 < (v.D:ℝ) := by exact_mod_cast hD
  have hp := round_up
    (p.t*(d.M+1)*v.D*S + d.M*p.L*v.D*S + A*v.s*S + (d.M+1)*p.x*d.r*v.s)
    (A*v.D) (by unfold A; positivity)
  have hn := round_down
    (p.t*d.a*v.D + d.M*2*A*v.D*S + p.u*v.s*S + p.x*(d.M*d.a*v.s+(d.M+1)*d.i*v.c))
    (A*v.D)
  change _ ≤ (v.positive d p:ℝ)*((A*v.D:ℕ):ℝ) at hp
  change (v.negative d p:ℝ)*((A*v.D:ℕ):ℝ) ≤ _ at hn
  unfold exponent rd sin cos Affine.read
  simp only [A,S] at hp hn ⊢
  push_cast at hp hn ⊢
  field_simp
  linarith only [hp,hn]

private theorem read_eq (x : ℕ) : Affine.read x = rd (x*1000) := by
  simp only [Affine.read,rd,A]
  push_cast
  ring

private theorem radial_bounds (hv : v.Good) (hd : d.Fits r) (p : Row)
    (hz : p.z₀*1000*v.D ≤ d.a*v.s) (hz' : d.b*v.s ≤ p.z₁*1000*v.D) :
    read p.z₀ ≤ r.a*v.sin ∧ r.a*v.sin ≤ read p.z₁ := by
  have hr : 0 < (v.D:ℝ) := by exact_mod_cast hv.D
  rw [read_eq,read_eq]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hd.a v.sin_nonneg)
    rw [sin,← mul_div_assoc,le_div_iff₀ hr]
    unfold val rd
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hz) (by norm_num)
  · refine (mul_le_mul_of_nonneg_right hd.b v.sin_nonneg).trans ?_
    rw [sin,← mul_div_assoc,div_le_iff₀ hr]
    unfold val rd
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hz') (by norm_num)

theorem endpoint_product (hd : d.Fits r) (hv : v.Good) {e : Ep}
    (he : v.epOK d e = true) :
    endpointPi9 r.a r.w *
      ‖(targetPolynomial (r.a:ℂ) r.y).eval
        ((r.a:ℂ)-((r.a*v.cos:ℝ):ℂ)*v.line (primitiveMean r.a r.w))‖ ≤ rd (v.ep d e) := by
  rw [projection hv]
  cases e with
  | none =>
    have h0 : v.s = 0 := of_decide_eq_true he
    have h := (primitive_origin_bound r.positive_degree r.pos.le r.budget r.closed).trans
      (min_le_left _ _)
    norm_num [axis,sin,h0,ep,S,rd]
    exact h
  | some c =>
    let p := c.row
    let z := primitiveMean r.a r.w
    simp only [epOK,allowed,decide_eq_true_eq] at he
    obtain ⟨hn,hb,hH,hy,hv',hz,hz',hfit⟩ := he
    have hB : r.a ≤ read p.B := by
      rw [read_eq]
      exact hd.b.trans (rd_mono hb)
    have hH' : 5*read p.B ≤ 3*read p.H := by
      unfold Affine.read
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hH) (Nat.cast_nonneg _)
    have hy' : read p.y = 0 := by simp [p,Affine.read,hy]
    have hv'' : read p.v = 1 := by norm_num [p,Affine.read,hv',A]
    obtain ⟨hL,hR⟩ := radial_bounds hv hd p hz hz'
    rw [hd.M] at hn
    have hrot := c.sound.rotated r hn hB hH' hy' hv'' (axis_unit hv z) v.sin_nonneg hL hR
    rw [axis_im,axis_mul] at hrot
    refine hrot.trans ?_
    have hx := expUp_bound hfit ((exponent_bounds v p hd).trans (exponent_round hv p d))
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hd.b v.cos_nonneg) hx
      (Real.exp_pos _).le (mul_nonneg (Box.vnonneg _) v.cos_nonneg)).trans ?_
    have hD := hv.D
    rw [ep]
    refine le_trans ?_ (Box.vquo _ (S*v.D) (by unfold S; positivity))
    unfold val cos S
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring_nf
    exact le_rfl

end
end Borcea.Seven.Turn.Dir
