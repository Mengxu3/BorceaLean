import Borcea.Step9
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

open Set MeasureTheory Real
namespace Borcea
noncomputable section

def meanI (m : ℕ) (l x : ℝ) : ℝ :=
  ((m:ℝ)+1) * ∫ v in (0:ℝ)..x, (l+v^2/(1-l))^((m:ℝ)/2)

def meanH (m : ℕ) (l a : ℝ) : ℝ :=
  ((m:ℝ)+1) * ∫ v in (0:ℝ)..1, (l+a*v^2)^((m:ℝ)/2)
end
end Borcea
