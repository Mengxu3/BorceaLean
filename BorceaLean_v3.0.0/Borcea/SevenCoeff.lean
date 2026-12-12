import Borcea.SevenCoeffTheory
import Borcea.SevenCoeffCode
import Borcea.SevenCos
import Borcea.CentralKernelRound

/-!
# Enclosures for the projected coefficients through degree two

The absolute imaginary coordinate of the mean and the chosen
nonnegative angle give nonnegative sine and cosine factors. With
these signs fixed the interval bounds follow by monotonicity.
-/

open Real
namespace Borcea.Seven.Region
open Central
open Central.Box
noncomputable section

private theorem lower {P N : ℕ} {z : ℝ} (hz : -1000 ≤ z)
    (h : (P:ℝ)-N ≤ 2*10000000000^3*z) :
    val ((2000*S^3+P-N)/(2*S^2))-1000 ≤ z := by
  rcases le_total N (2000*S^3+P) with hs | hs
  · have hd := Nat.div_mul_le_self (2000*S^3+P-N) (2*S^2)
    have he := (Nat.cast_le (α:=ℝ)).mpr hd
    rw [Nat.cast_mul,Nat.cast_sub hs] at he
    unfold S val at *
    push_cast at he
    linarith only [h,he]
  · rw [Nat.sub_eq_zero_of_le hs,Nat.zero_div,val,Nat.cast_zero]
    linarith only [hz]

private theorem upper {P N : ℕ} {z : ℝ}
    (h : 2*10000000000^3*z ≤ (P:ℝ)-N) :
    z ≤ val ((2000*S^3+P-N)/(2*S^2)+1)-1000 := by
  have hd := Nat.lt_mul_div_succ (2000*S^3+P-N) (by decide : 0 < 2*S^2)
  have he := (Nat.cast_le (α:=ℝ)).mpr hd.le
  rw [Nat.cast_mul] at he
  have hs := sub_cast_upper (2000*S^3+P) N
  unfold S val at *
  push_cast at he hs ⊢
  linarith only [h,he,hs]

private theorem shift_lo {x : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : val x-1 ≤ z) :
    val (x-S) ≤ z := by
  rcases le_total x S with h' | h'
  · simpa only [Nat.sub_eq_zero_of_le h',val,Nat.cast_zero,zero_div] using hz
  · unfold val at h ⊢
    rw [Nat.cast_sub h']
    unfold S
    push_cast
    linarith only [h]

private theorem shift_hi {x : ℕ} {z : ℝ} (h : z ≤ val x-1) :
    z ≤ val (x-S) := by
  have hs := sub_cast_upper x S
  unfold val at h ⊢
  unfold S at hs ⊢
  push_cast at hs
  linarith only [h,hs]

variable {m : ℕ} {r : Residual m} {d : Region}

private theorem trig (h : d.Fits r) :
    val d.ca ≤ cos (val d.β) ∧ cos (val d.β) ≤ val d.cb ∧
    val d.sa ≤ sin (val d.β) ∧ sin (val d.β) ≤ val d.sb := by
  have hb : val d.β ≤ π/2 := by
    unfold val
    linarith only [pi_gt_d2,show (d.β:ℝ) ≤ 15000000000 by exact_mod_cast h.β]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [pi_pos,vnonneg d.β] : -(π/2) ≤ val d.β) hb
  have hs := sin_nonneg_of_nonneg_of_le_pi (vnonneg d.β) (by linarith only [hb,pi_pos])
  exact ⟨shift_lo hc (cLo_le (by rw [abs_of_nonneg (vnonneg d.β)])),
    shift_hi (cos_le_cHi h.β),shift_lo hs (sLo_le h.β),shift_hi (sin_le_sHi h.β)⟩

private theorem second (h : d.Fits r) :
    ((d.lowPos 2:ℝ)-d.lowNeg 2 ≤ 2*10000000000^3*d.coeff r 2) ∧
    (2*10000000000^3*d.coeff r 2 ≤ (d.highPos 2:ℝ)-d.highNeg 2) := by
  obtain ⟨hc,hc',hs,hs'⟩ := trig h
  let x := (primitiveMean r.a r.w).re
  let y := |(primitiveMean r.a r.w).im|
  have hx : 0 ≤ x := (vnonneg _).trans h.l
  have hy : 0 ≤ y := abs_nonneg _
  have hcos := (vnonneg _).trans hc
  have hsin := (vnonneg _).trans hs
  have ha : val d.l^2*cos (val d.β) ≤ x^2*cos (val d.β) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vnonneg _) h.l 2) hcos
  have hb : val d.l^2*val d.ca ≤ x^2*cos (val d.β) :=
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ha
  have he : x^2*cos (val d.β) ≤ val d.r^2*val d.cb :=
    mul_le_mul (pow_le_pow_left₀ hx h.re 2) hc' hcos (sq_nonneg _)
  have hf : val d.i^2*val d.ca ≤ y^2*cos (val d.β) :=
    mul_le_mul (pow_le_pow_left₀ (vnonneg _) h.i 2) hc (vnonneg _) (sq_nonneg _)
  have hg : y^2*cos (val d.β) ≤ val d.j^2*val d.cb :=
    mul_le_mul (pow_le_pow_left₀ hy h.j 2) hc' hcos (sq_nonneg _)
  have hj : val d.l*val d.i*val d.sa ≤ x*y*sin (val d.β) :=
    mul_le_mul (mul_le_mul h.l h.i (vnonneg _) hx) hs (vnonneg _) (mul_nonneg hx hy)
  have hk : x*y*sin (val d.β) ≤ val d.r*val d.j*val d.sb :=
    mul_le_mul (mul_le_mul h.re h.j hy (vnonneg _)) hs' hsin
      (mul_nonneg (vnonneg _) (vnonneg _))
  have hv : val d.l^2+val d.i^2 ≤ x^2+y^2 :=
    add_le_add (pow_le_pow_left₀ (vnonneg _) h.l 2) (pow_le_pow_left₀ (vnonneg _) h.i 2)
  have hm : 1 ≤ m := r.positive_degree
  have hm' : 0 ≤ (m:ℝ)*((m:ℝ)-1) := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast hm))
  have ht : |2*d.coeff r 2-(m:ℝ)*(m-1)*((x^2-y^2)*cos (val d.β)-2*x*y*sin (val d.β))|
      ≤ (m:ℝ)*(1-x^2-y^2) := d.coeff_two r
  obtain ⟨ht,ht'⟩ := abs_le.mp ht
  have hp := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)
  have hl := mul_le_mul_of_nonneg_left
    (sub_le_sub hb (add_le_add hg (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)))) hm'
  have hu := mul_le_mul_of_nonneg_left
    (sub_le_sub he (add_le_add hf (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)))) hm'
  simp only [lowPos,lowNeg,highPos,highNeg,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,if_false,h.M,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,
    Nat.cast_add,Nat.cast_pow,S,Nat.cast_ofNat]
  unfold val at hp hl hu
  constructor
  · linarith only [ht,hp,hl]
  · linarith only [ht',hp,hu]

theorem coeff_bounds (h : d.Fits r) {k : ℕ} (hk : k ≤ 2) :
    val (d.lo k)-1000 ≤ d.coeff r k ∧ d.coeff r k ≤ val (d.hi k)-1000 := by
  suffices (d.lowPos k:ℝ)-d.lowNeg k ≤ 2*10000000000^3*d.coeff r k ∧
      2*10000000000^3*d.coeff r k ≤ (d.highPos k:ℝ)-d.highNeg k by
    exact ⟨lower (d.coeff_min r h.upper hk) this.1,upper this.2⟩
  obtain ⟨hc,hc',hs,hs'⟩ := trig h
  interval_cases k
  · rw [coeff_zero]
    simp only [lowPos,lowNeg,highPos,highNeg,if_true,Nat.cast_mul,Nat.cast_pow,S,Nat.cast_ofNat,Nat.cast_zero]
    unfold val at hc hc'
    constructor <;> linarith only [hc,hc']
  · rw [coeff_one]
    have hx := (vnonneg _).trans h.l
    have hy := (vnonneg _).trans h.i
    have hl := mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul h.i hs (vnonneg _) hy)
      (mul_le_mul h.re hc' ((vnonneg _).trans hc) (vnonneg _))) (Nat.cast_nonneg m)
    have hu := mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul h.j hs' ((vnonneg _).trans hs) (vnonneg _))
        (mul_le_mul h.l hc (vnonneg _) hx)) (Nat.cast_nonneg m)
    simp only [lowPos,lowNeg,highPos,highNeg,h.M,one_ne_zero,if_false,if_true,Nat.cast_mul,S,Nat.cast_ofNat]
    unfold val at hl hu
    constructor <;> linarith only [hl,hu]
  · exact second h

end
end Borcea.Seven.Region
