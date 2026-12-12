import Borcea.ExteriorFastOps

/-! The signed corrections use one natural subtraction, clipped at
zero only after adding the two nonnegative radial terms. -/
namespace Borcea.Exterior.Fast

private theorem floor_signed (a b d L : ℕ) (hd : 0 < d) :
    L*(a-b)/d = ⌊(L:ℚ)*(((a:ℚ)-b)/d)⌋₊ := by
  by_cases h : b ≤ a
  · rw [← Nat.cast_sub h,← mul_div_assoc,← Nat.cast_mul,Nat.floor_div_eq_div]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.mul_zero,Nat.zero_div]
  have ht : (a:ℚ) ≤ b := by exact_mod_cast le_of_not_ge h
  exact (Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)))).symm

private theorem combine {g v w : F} {x y z : ℚ} (hg : g.Has x) (hv : v.Has y) (hw : w.Has z)
    (a L : ℕ) :
    let k := g.q*a
    let h := v.q*w.q*S
    L*(g.p*h+k*(v.p*w.q)-k*(w.p*v.q))/(g.q*h) =
      ⌊(L:ℚ)*(x+(y-z)*((a:ℚ)/S))⌋₊ := by
  obtain ⟨hg,rfl⟩ := hg
  obtain ⟨hv,rfl⟩ := hv
  obtain ⟨hw,rfl⟩ := hw
  have hs := S_pos
  dsimp only
  rw [floor_signed _ _ _ _ (by positivity)]
  congr 2
  push_cast
  field_simp
  ring

theorem F.Has.correct {g v w : F} {x y z : ℚ} (hg : g.Has x) (hv : v.Has y) (hw : w.Has z)
    {b B : ℕ} (hb : b ≤ B) (L : ℕ) :
    g.correct v w b B L =
      ⌊(L:ℚ)*(x+min ((y-z)*((b:ℚ)/S)) ((y-z)*((B:ℚ)/S)))⌋₊ := by
  have hs := S_pos
  have h : (b:ℚ)/S ≤ (B:ℚ)/S := div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  unfold F.correct
  by_cases he : y ≤ z
  · rw [if_pos ((hv.le hw).mpr he),min_eq_right (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr he))]
    exact combine hg hv hw B L
  · rw [if_neg (mt (hv.le hw).mp he),
      min_eq_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (le_of_not_ge he)))]
    exact combine hg hv hw b L

end Borcea.Exterior.Fast
