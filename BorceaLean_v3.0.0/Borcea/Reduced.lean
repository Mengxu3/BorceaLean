import Borcea.FarLarge
import Borcea.FarFiniteRanks
import Borcea.FarComparison

namespace Borcea
noncomputable section
namespace Far

def FiniteCheck : Prop :=
  ∀ m k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
    d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖

def DiagonalCheck : Prop :=
  ∀ m k h : ℕ, 80 ≤ m → m = h+k → k ≤ 8 → ∀ z : ℂ,
    ‖z‖ ≤ (m:ℝ)*r k → 27/100 ≤ ‖(diag h k).eval z‖

theorem radius_reduction (hf : FiniteCheck) (hd : DiagonalCheck)
    {m : ℕ} (hm : 6 ≤ m) (s : Residual m) : s.a < outerCut m := by
  by_cases hl : m ≤ 79
  · exact finite_cut_of_ranks s hm hl (hf m)
  have hu : 80 ≤ m := by omega
  have h := s.radius_of_diagonal hu (fun k h => hd m k h hu)
  simp only [outerCut,if_neg (by omega : ¬m ≤ 6),if_neg (by omega : ¬m ≤ 7),
    if_neg (by omega : ¬m ≤ 14),if_neg (by omega : ¬m ≤ 18),if_neg (by omega : ¬m ≤ 21),
    if_neg (by omega : ¬m ≤ 23),if_neg (by omega : ¬m ≤ 28)]
  exact h

end Far

end
end Borcea
