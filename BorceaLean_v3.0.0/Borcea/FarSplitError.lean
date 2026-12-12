import Borcea.BoxCheck

/-! Scalar upper bound for the interpolation error in Section 4. -/
namespace Borcea.Far
noncomputable section

def H (k : ℕ) (u : ℝ) : ℝ := 1-((k:ℝ)+2)/80-u/4

def errorSum (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ((k.choose j:ℝ)*((j+2).factorial:ℝ)/(2*(H k u)^(j+3))) *
    ((1-u)/(max (k:ℝ) 1))^j

theorem H_pos {k : ℕ} (hk : k ≤ 8) {u : ℝ} (hu : u ≤ 1) : 0 < H k u := by
  have hk' : (k:ℝ) ≤ 8 := by exact_mod_cast hk
  unfold H
  linarith

end
end Borcea.Far
