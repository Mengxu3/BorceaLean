import Borcea.ExteriorFastBase
import Mathlib.Algebra.Order.Floor.Semifield

namespace Borcea.Exterior.Fast

theorem S_pos : 0 < S := by decide
theorem S_posQ : 0 < (S:ℚ) := by exact_mod_cast S_pos

variable {v w : F} {x y : ℚ}

theorem F.Has.plus (hv : v.Has x) (hw : w.Has y) : (v.plus w).Has (x+y) := by
  obtain ⟨hv,rfl⟩ := hv
  obtain ⟨hw,rfl⟩ := hw
  refine ⟨Nat.mul_pos hv hw,?_⟩
  simp only [F.plus,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem F.Has.scale (hv : v.Has x) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (v.scale n d).Has (x*((n:ℚ)/d)) := by
  obtain ⟨hv,rfl⟩ := hv
  refine ⟨Nat.mul_pos hv hd,?_⟩
  simp only [F.scale,Nat.cast_mul]
  ring

theorem F.Has.le (hv : v.Has x) (hw : w.Has y) : v.le w = true ↔ x ≤ y := by
  obtain ⟨hv,rfl⟩ := hv
  obtain ⟨hw,rfl⟩ := hw
  rw [F.le,decide_eq_true_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem F.Has.down (hv : v.Has x) (L : ℕ) : v.down L = ⌊(L:ℚ)*x⌋₊ := by
  rw [F.down,hv.2,← mul_div_assoc,← Nat.cast_mul,Nat.floor_div_eq_div]

end Borcea.Exterior.Fast
