import Borcea.ExteriorCheck
import Borcea.ExteriorHigh
import Borcea.ExteriorPlan
import Borcea.ExteriorFastSound

/-! The three roots of the subdivision cover the entire compact range.
The degree-scale trim and both closed children preserve every actual point. -/
namespace Borcea.Exterior
noncomputable section

variable {m : ℕ} {x : Residual m} {d : NatRange}

namespace NatRange

theorem trim_covers (hr : d.r.Covers x) (hm : 29 ≤ m) : d.trim.r.Covers x := by
  refine ⟨hr.t,hr.T,hr.b,hr.B,?_,hr.U⟩
  change ((((max d.L (29*d.t):ℕ):ℚ)/1000000000:ℚ):ℝ) ≤ (m:ℝ)/x.a
  rcases le_total (29*d.t) d.L with h|h
  · rw [max_eq_left h]
    exact hr.L
  · rw [max_eq_right h]
    have ht := hr.t
    change (((d.t:ℚ)/1000000000:ℚ):ℝ) ≤ 1/x.a at ht
    push_cast at ht ⊢
    have hm' : (29:ℝ) ≤ m := by exact_mod_cast hm
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 29)).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hm' x.pos.le

theorem split_covers (hr : d.r.Covers x) (hm : 29 ≤ m) (a : Axis) :
    (d.left a).r.Covers x ∨ (d.right a).r.Covers x := by
  have h := trim_covers hr hm
  cases a with
  | t =>
    rcases le_total (1/x.a) (((d.left .t).r.T):ℝ) with he|he
    · exact Or.inl ⟨h.t,he,h.b,h.B,h.L,h.U⟩
    · exact Or.inr ⟨he,h.T,h.b,h.B,h.L,h.U⟩
  | b =>
    rcases le_total (x.a*(primitiveMean x.a x.w).re) (((d.left .b).r.B):ℝ) with he|he
    · exact Or.inl ⟨h.t,h.T,h.b,he,h.L,h.U⟩
    · exact Or.inr ⟨h.t,h.T,he,h.B,h.L,h.U⟩
  | l =>
    rcases le_total ((m:ℝ)/x.a) (((d.left .l).r.U):ℝ) with he|he
    · exact Or.inl ⟨h.t,h.T,h.b,h.B,h.L,he⟩
    · exact Or.inr ⟨h.t,h.T,h.b,h.B,he,h.U⟩

theorem Accepted.integral (ok : d.Accepted) (hr : d.r.Covers x)
    (hm : 29 ≤ m) (ha : 2 ≤ x.a) (hmean : ‖primitiveMean x.a x.w‖ ≤ 9/10)
    (hrad : Radial x) : x.IntegralEstimate := by
  obtain ⟨p,hp⟩ := ok
  induction p generalizing d with
  | empty =>
    rw [run,decide_eq_true_eq] at hp
    have h := trim_covers hr hm
    have hu := h.L.trans h.U
    change (((d.trim.L:ℚ)/1000000000:ℚ):ℝ) ≤ (((d.U:ℚ)/1000000000:ℚ):ℝ) at hu
    push_cast at hu
    have hh : (d.U:ℝ) < d.trim.L := by exact_mod_cast hp
    linarith
  | leaf g =>
    rw [run] at hp
    exact (trim_covers hr hm).integral hm ha hmean hrad (d.trim.accept g hp)
  | split a l r ihl ihr =>
    rw [run,Bool.and_eq_true] at hp
    rcases split_covers hr hm a with h|h
    · exact ihl h hp.1
    · exact ihr h hp.2

theorem initial_covers (ha : 2 ≤ x.a) (hu : x.a ≤ (m:ℝ)/6)
    (hl : (m:ℝ)/x.a ≤ 625) :
    (start 0 100000000).r.Covers x ∨ (start 100000000 300000000).r.Covers x ∨
      (start 300000000 500000000).r.Covers x := by
  have hp := x.pos
  have ht := one_div_pos.mpr hp
  have ht' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) ha
  have hh : 6 ≤ (m:ℝ)/x.a := by rw [le_div_iff₀ hp]; linarith
  obtain ⟨hb,hb'⟩ := alpha_bounds x
  rw [one_div] at ht ht'
  rcases le_total x.a⁻¹ (1/10) with h|h
  · left
    constructor <;> norm_num [start,r] <;> linarith
  rcases le_total x.a⁻¹ (3/10) with h'|h'
  · right; left
    constructor <;> norm_num [start,r] <;> linarith
  · right; right
    constructor <;> norm_num [start,r] <;> linarith

end NatRange

theorem of_checks (h₀ : (NatRange.start 0 100000000).Accepted)
    (h₁ : (NatRange.start 100000000 300000000).Accepted)
    (h₂ : (NatRange.start 300000000 500000000).Accepted)
    (hm : 29 ≤ m) (hmean : ‖primitiveMean x.a x.w‖ ≤ 9/10)
    (ha : 2 ≤ x.a) (hu : x.a ≤ (m:ℝ)/6) : x.IntegralEstimate := by
  have hrad : Radial x := fun _ hy hy' => extrad x ha hy hy'
  rcases le_total 625 ((m:ℝ)/x.a) with hl|hl
  · exact high x hm ha hmean hrad hl
  rcases NatRange.initial_covers ha hu hl with h|h|h
  · exact h₀.integral h hm ha hmean hrad
  · exact h₁.integral h hm ha hmean hrad
  · exact h₂.integral h hm ha hmean hrad

end
end Borcea.Exterior
