import Borcea.FarSplit
import Borcea.FarOrigin

/-! The original and compressed integrals for the separator argument. -/
namespace Borcea.Far.Split
noncomputable section
variable {m k h : ℕ} (d : Split m k h)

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

end
end Borcea.Far.Split
