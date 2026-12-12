import Borcea.Remaining

/-! # The primitive at the origin in §4 -/
open MeasureTheory
namespace Borcea
noncomputable section

def farZ {m : ℕ} (a : ℝ) (w : Fin m → ℂ) : ℂ :=
  ((m:ℂ)+1) * ∫ t in (0:ℝ)..1, ∏ j, (1-(t:ℂ)*(a:ℂ)*reciprocal8 a w j)

def farM (m : ℕ) (a₀ : ℝ) : ℝ :=
  (a₀^⌊(m:ℝ)*(a₀-2)/(a₀-1)⌋₊)⁻¹ * ((((m:ℝ)+1)-a₀)/m)^m

end
end Borcea
