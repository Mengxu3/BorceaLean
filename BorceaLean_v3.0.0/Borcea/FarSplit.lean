import Borcea.Remaining

/-!
# The separator at distance four in Section 4

The first list contains all critical points at distance at most four
from the selected root. The second list contains the remaining points.
An equivalence of label sets retains multiplicities.
-/

namespace Borcea.Far
noncomputable section

structure Split (m k h : ℕ) where
  a : ℝ
  b : Fin k → ℂ
  w : Fin h → ℂ
  size : k+h=m
  budget : (∑ i, ‖b i‖)+(∑ i, ‖w i‖) ≤ (m:ℝ)
  outer : 2*a ≤ (m:ℝ)+3
  high : (m:ℝ)/6 ≤ a
  near : ∀ i, 1 ≤ ‖(a:ℂ)-b i‖ ∧ ‖(a:ℂ)-b i‖ ≤ 4
  far : ∀ i, 4 ≤ ‖(a:ℂ)-w i‖

variable {m k h : ℕ}

theorem exists_split (s : Residual m) (ha : (m:ℝ)/6 ≤ s.a) :
    ∃ k h, ∃ d : Split m k h, ∃ e : Fin k ⊕ Fin h ≃ Fin m,
      d.a = s.a ∧ (∀ i, d.b i = s.w (e (.inl i))) ∧ (∀ i, d.w i = s.w (e (.inr i))) := by
  classical
  let p (j : Fin m) := ‖(s.a:ℂ)-s.w j‖ ≤ 4
  let k := Fintype.card {j // p j}
  let h := Fintype.card {j // ¬p j}
  let u : Fin k ≃ {j // p j} := (Fintype.equivFin _).symm
  let v : Fin h ≃ {j // ¬p j} := (Fintype.equivFin _).symm
  let e : Fin k ⊕ Fin h ≃ Fin m := (Equiv.sumCongr u v).trans (Equiv.sumCompl p)
  have hs : k+h = m := by simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr e
  have hb := (Equiv.sum_comp e (fun i => ‖s.w i‖)).trans_le s.sum_norm
  rw [Fintype.sum_sum_type] at hb
  refine ⟨k,h,⟨s.a,fun i => s.w (e (.inl i)),fun i => s.w (e (.inr i)),
    hs,hb,s.outer,ha,?_,?_⟩,e,rfl,fun _ => rfl,fun _ => rfl⟩
  · exact fun i => ⟨s.closed _,(u i).property⟩
  · exact fun i => le_of_not_ge (v i).property

def r (k : ℕ) : ℝ := min ((1+(4*(k:ℝ)-3)/80)/k) (83/120)

namespace Split
variable (d : Split m k h)

def x (i : Fin h) : ℂ := 1-(d.a:ℂ)*reciprocal8 d.a d.w i
def y (i : Fin k) : ℂ := 1-(d.a:ℂ)*reciprocal8 d.a d.b i
def ξ : ℂ := (∑ i, d.x i)/(h:ℂ)
def U : ℝ := (m:ℝ) - ∑ i, ‖d.b i‖
def u : ℝ := d.U/(m:ℝ)
def ω : ℝ := d.U/4
def ρ : ℝ := d.ω/(h:ℝ)
def W : ℝ := ((m:ℝ)-d.U)/k
def z (i : Fin k) : ℂ := (d.a:ℂ)*reciprocal8 d.a d.b i/(1-d.ξ)
def V : ℝ := ∑ i, ‖d.x i-d.ξ‖^2

include d
theorem size_real : (k:ℝ)+h = m := by exact_mod_cast d.size

theorem a_nonneg : 0 ≤ d.a := le_trans (by positivity) d.high

theorem far_cost : (∑ i, ‖d.w i‖) ≤ d.U := by unfold U; linarith [d.budget]

theorem U_nonneg : 0 ≤ d.U := le_trans (by positivity) d.far_cost

theorem near_lower (i : Fin k) : d.a-4 ≤ ‖d.b i‖ := by
  have h := norm_sub_norm_le (d.a:ℂ) (d.b i)
  rw [Complex.norm_of_nonneg d.a_nonneg] at h
  linarith [(d.near i).2]

theorem U_upper : d.U ≤ (m:ℝ) - k*(d.a-4) := by
  unfold U
  apply sub_le_sub_left
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.near_lower i)

theorem k_le (hm : 80 ≤ m) : k ≤ 8 := by
  have h : (80:ℝ) ≤ m := by exact_mod_cast hm
  by_contra! hk
  have hi : (9:ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
  have he := mul_le_mul_of_nonneg_right hi (show 0 ≤ d.a-4 by linarith [d.high])
  linarith [d.U_upper,d.U_nonneg,d.high]

theorem h_le (hm : 80 ≤ m) : 72 ≤ h := by
  have := d.k_le hm
  have := d.size
  omega

theorem U_le (hm : 80 ≤ m) : d.U ≤ h := by
  have hu : (80:ℝ) ≤ m := by exact_mod_cast hm
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ d.a-4 by linarith [d.high]) (Nat.cast_nonneg (α:=ℝ) k)
  linarith [d.size_real,d.U_upper]

theorem u_nonneg : 0 ≤ d.u := div_nonneg d.U_nonneg (by positivity)

theorem u_le (hm : 80 ≤ m) : d.u ≤ 1-(k:ℝ)*(1/6-4/80) := by
  have hu : (80:ℝ) ≤ m := by exact_mod_cast hm
  rw [u,div_le_iff₀ (by linarith : 0 < (m:ℝ))]
  have ht := mul_le_mul_of_nonneg_left (show (m:ℝ)*(1/6-4/80) ≤ d.a-4 by linarith [d.high])
    (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [d.U_upper,ht]

theorem ρ_nonneg : 0 ≤ d.ρ := div_nonneg (div_nonneg d.U_nonneg (by norm_num)) (by positivity)

theorem ρ_le (hm : 80 ≤ m) : d.ρ ≤ 1/4 := by
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 72) (d.h_le hm)
  rw [ρ,ω,div_le_iff₀ (by positivity : 0 < (h:ℝ))]
  linarith [d.U_le hm]

end Split
end
end Borcea.Far
