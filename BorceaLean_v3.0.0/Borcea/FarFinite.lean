import Borcea.Coverage
import Borcea.FarOrigin

/-!
# A variable separator for the finite range of Section 4

The near list is sorted by distance from the selected root. An endpoint
of an actual distance is retained in the data whenever the separator
lies strictly above its lower threshold.
-/
namespace Borcea.Far
noncomputable section

structure FiniteSplit (m k h : ℕ) where
  a : ℝ
  b : Fin k → ℂ
  w : Fin h → ℂ
  T : ℝ
  lo : ℝ
  hi : ℝ
  size : k+h=m
  budget : (∑ i, ‖b i‖)+(∑ i, ‖w i‖) ≤ (m:ℝ)
  outer : 2*a ≤ (m:ℝ)+3
  high : outerCut m ≤ a
  near : ∀ i, 1 ≤ ‖(a:ℂ)-b i‖ ∧ ‖(a:ℂ)-b i‖ ≤ T
  far : ∀ i, T ≤ ‖(a:ℂ)-w i‖
  ordered : ∀ i j, i ≤ j → ‖(a:ℂ)-b i‖ ≤ ‖(a:ℂ)-b j‖
  hit : lo < T → ∃ i, ‖(a:ℂ)-b i‖ = T
  Tlo : lo ≤ T
  Thi : T ≤ hi
  lo_gt : 1 < lo
  hi_le : hi ≤ outerCut m - 1
  h_three : 3 ≤ h

namespace FiniteSplit
variable {m k h : ℕ} (d : FiniteSplit m k h)

def x (i : Fin h) : ℂ := 1-(d.a:ℂ)*reciprocal8 d.a d.w i
def y (i : Fin k) : ℂ := 1-(d.a:ℂ)*reciprocal8 d.a d.b i
def ξ : ℂ := (∑ i, d.x i)/(h:ℂ)
def U : ℝ := (m:ℝ) - ∑ i, ‖d.b i‖
def u : ℝ := d.U/(m:ℝ)
def ω : ℝ := d.U/d.T
def ρ : ℝ := d.ω/(h:ℝ)
def z (i : Fin k) : ℂ := (d.a:ℂ)*reciprocal8 d.a d.b i/(1-d.ξ)
def V : ℝ := ∑ i, ‖d.x i-d.ξ‖^2
def J : ℝ := if d.lo < d.T then 1 else 0
def D : ℝ := max 1 ((k:ℝ)*d.a-m+d.U-(k-1:ℝ)*d.T)
def E : ℝ := max (max d.D (d.a-((m:ℝ)-d.U)/k)) (d.J*d.T)
def H : ℝ := max (max 0 ((k:ℝ)*(d.a-1)-m+d.U)) (d.J*(d.T-1))
def W : ℝ := ((m:ℝ)-d.U-(d.a/d.T-1)*d.H)/k
def R (δ : ℝ) : ℝ := min (d.a/d.D) (((m:ℝ)+1-d.U+(k-1:ℝ)*d.T)/k)/δ
def S (δ : ℝ) : ℝ := min (d.R δ) (d.a/(d.E*δ))
def Q : ℝ := if d.U < d.a then d.U/d.a else
  max (d.U/d.a) (1/2+(d.U^2-d.a^2)/(2*d.T^2))
def σ : ℝ := 1 + d.a/d.T

def Z : ℂ := ((m:ℂ)+1)*∫ t in (0:ℝ)..1,
  (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * ∏ i, (1-(t:ℂ)+(t:ℂ)*d.x i)

def Z0 : ℂ := ((m:ℂ)+1)*∫ t in (0:ℝ)..1,
  (∏ i, (1-(t:ℂ)+(t:ℂ)*d.y i)) * (1-(t:ℂ)+(t:ℂ)*d.ξ)^h

def Zstar : ℂ := ((m:ℂ)+1)*(1-d.ξ)⁻¹ *
  ∫ t in (0:ℝ)..1, (1-(t:ℂ))^h * ∏ i, (1-(t:ℂ)*d.z i)

theorem Z_eq (s : Residual m) (e : Fin k ⊕ Fin h ≃ Fin m) (ha : d.a = s.a)
    (hb : ∀ i, d.b i = s.w (e (.inl i))) (hw : ∀ i, d.w i = s.w (e (.inr i))) :
    d.Z = farZ s.a s.w := by
  unfold Z farZ
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← Equiv.prod_comp e (fun i => 1-(t:ℂ)*(s.a:ℂ)*reciprocal8 s.a s.w i),
    Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [y,reciprocal8,ha,hb]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    simp only [x,reciprocal8,ha,hw]
    ring

end FiniteSplit
end
end Borcea.Far
