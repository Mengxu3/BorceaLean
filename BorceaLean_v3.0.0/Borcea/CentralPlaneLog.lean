import Borcea.CentralPlaneCheck
import Mathlib

/-! # Rigorous upper logarithm for critical support planes -/

namespace Borcea.Central.Plane
noncomputable section

theorem remainder (x : ℝ) (hx : 0 ≤ x) :
    let z := x/(x+2)
    let s := ∑ j ∈ Finset.range 8, (2:ℝ)*(1/(2*(j:ℝ)+1))*z^(2*j+1)
    s ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ s+2*(1/17)*z^17/(1-z^2) := by
  intro z s
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : 0 < x+2)).mpr (by linarith)
  have ht : HasSum (fun j : ℕ =>
      (2:ℝ)*(1/(2*((j+8:ℕ):ℝ)+1))*z^(2*(j+8)+1)) (Real.log (1+x)-s) :=
    (hasSum_nat_add_iff' 8).mpr (Real.hasSum_log_one_add hx)
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (by nlinarith : z^2 < 1)).mul_left (2*(1/17)*z^17)
  have hh (j : ℕ) : (2:ℝ)*(1/(2*((j+8:ℕ):ℝ)+1))*z^(2*(j+8)+1) ≤
      2*(1/17)*z^17*(z^2)^j := by
    rw [show 2*(j+8)+1 = 17 + 2*j by omega,pow_add,pow_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j])
  have he := hasSum_le hh ht hg
  have hl : 0 ≤ Real.log (1+x)-s := hasSum_le (fun _ => by positivity) hasSum_zero ht
  rw [← div_eq_mul_inv] at he
  constructor <;> linarith only [hl,he]


def poly (z : ℝ) := 2*z+2/3*z^3+2/5*z^5+2/7*z^7+2/9*z^9+2/11*z^11+
  2/13*z^13+2/15*z^15+9/68*z^17

theorem log_arg {v : ℝ} (hl : 1 ≤ v) (hu : v ≤ 2) :
    Real.log v ≤ poly ((v-1)/(v+1)) := by
  have h := (remainder (v-1) (sub_nonneg.mpr hl)).2
  rw [show 1+(v-1) = v by ring, show v-1+2 = v+1 by ring] at h
  let z := (v-1)/(v+1)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (by linarith)
  have hz' : z ≤ 1/3 := (div_le_iff₀ (by linarith : 0 < v+1)).mpr (by linarith)
  have hp : 0 < 1-z^2 := by nlinarith
  have he : 2*(1/17)*z^17/(1-z^2) ≤ 9/68*z^17 := by
    rw [div_le_iff₀ hp]
    have hi : 0 ≤ 1-9*z^2 := by nlinarith
    linarith only [mul_nonneg hi (show 0 ≤ z^17 by positivity)]
  apply h.trans
  apply (add_le_add_left he _).trans
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, poly]
  dsimp only [z]
  norm_num

set_option maxHeartbeats 600000 in
private theorem round_log (a b : Nat) (hb : 0 < b) :
    poly ((a:ℝ)/b) ≤
      ((↑((series a b*10000000000/(3063060*b^17)) : Nat) : ℝ)+1)/10000000000 := by
  let P := series a b
  let Q := 3063060*b^17
  have hq : 0 < Q := by unfold Q; positivity
  have h : (P:ℝ)*10000000000 ≤ (Q:ℝ)*(((P*10000000000/Q:Nat):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (P*10000000000) hq).le
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have he : poly ((a:ℝ)/b) = (P:ℝ)/Q := by
    simp only [P,Q,poly,series,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
    push_cast
    field_simp
    ring
  rw [he,div_le_div_iff₀ (by exact_mod_cast hq) (by norm_num), mul_comm _ (Q:ℝ)]
  exact h

theorem log_upper {p k : Nat} (hl : 2^k ≤ p) (hu : p ≤ 2*2^k) :
    Real.log ((p:ℝ)/M) ≤ (logHi p k:ℝ)/10000000000 - 20 := by
  have h₂ : 0 < (2:ℝ)^k := by positivity
  have hl' : (2:ℝ)^k ≤ p := by exact_mod_cast hl
  have hu' : (p:ℝ) ≤ 2*2^k := by exact_mod_cast hu
  have hp := h₂.trans_le hl'
  have hh := log_arg ((one_le_div h₂).mpr hl') ((div_le_iff₀ h₂).mpr hu')
  have he : ((p:ℝ)/2^k-1)/((p:ℝ)/2^k+1) =
      ((p-2^k:Nat):ℝ)/((p+2^k:Nat):ℝ) := by
    rw [Nat.cast_sub hl]
    push_cast
    field_simp
  rw [he] at hh
  have hb := hh.trans (round_log _ _ (by positivity))
  rw [Real.log_div hp.ne' h₂.ne', Real.log_pow] at hb
  have hm : (M:ℝ) = 2^24 := by norm_num [M]
  rw [hm, Real.log_div hp.ne' (by positivity), Real.log_pow]
  unfold logHi
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
  have hlog : Real.log 2 ≤ 6931471808/10000000000 := by linarith [Real.log_two_lt_d9]
  linarith only [hb, Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (k:ℝ) by positivity)]

end
end Borcea.Central.Plane
