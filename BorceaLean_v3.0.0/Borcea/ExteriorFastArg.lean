import Borcea.ExteriorFastPoints
import Borcea.ExteriorFastPenalty

/-! The natural-number exponent in the executable checker is exactly
the floor of its rational counterpart, including both possible signs
of the coefficient multiplying the interval for the scaled mean. -/

namespace Borcea.Exterior
open Fast

private theorem keep {u v w : F} {x y z : ℚ} (hu : u.Has x) (hv : v.Has y) (hw : w.Has z) :
    v.le ((u.scale 2 1).plus w) = true ↔ y-z ≤ 2*x := by
  rw [hv.le ((hu.scale 2 (by decide : 0 < 1)).plus hw)]
  push_cast
  constructor <;> intro h <;> linarith

private theorem arg_core (d : NatRange) (ht : d.t ≤ d.T) (ht' : 2*d.T ≤ S)
    (hb : d.b ≤ d.B) {n i j : ℕ} (hn : 0<n) (hi : i ≤ j) (hj : j ≤ 2*n) :
    d.arg n i j = ⌊(d.L:ℚ) * G ((i:ℚ)/n) ((j:ℚ)/n) (d.t/S) (d.T/S) (d.b/S) (d.B/S)⌋₊ := by
  have hs := S_pos
  have hT : d.T ≤ S := by omega
  have h0 := (tailF_has (i:=i) (T:=d.T) hn).down d.L
  unfold NatRange.arg G
  dsimp only
  simp only [h0, branch hn]
  split
  · rfl
  next h =>
    have h₁ : j*d.T < n*S := lt_of_not_ge h
    have h₂ : j*d.t < n*S := (Nat.mul_le_mul_left _ ht).trans_lt h₁
    have h₃ : i*d.t < n*S := (Nat.mul_le_mul_right _ hi).trans_lt h₂
    have hu := uF_has (i:=i) hn h₁
    have hv := (bhiF_has hn hT h₁).scale d.T S_pos
    have hw := wF_has (j:=j) (T:=d.T) hn
    have he := keep hu hv hw
    rw [mul_comm (bhi _ _), ← mul_sub] at he
    simp only [vF, he]
    have hm := (midF_has (i:=i) (b:=d.b) hn h₁).down d.L
    rw [hm]
    split
    · have hg := splitF_has hn (by omega : 2*d.t ≤ S) hi hj h₂
      have h₄ := hg.correct ((bloF_has hn (ht.trans hT) h₃).scale 2 (by decide : 0 < 1))
        (frac_has hn h₁) hb d.L
      have h₅ := hg.correct (hu.plus hw) hv hb d.L
      have hk : ∀ a b c : ℚ, a+b-c = a-(c-b) := by intros;ring
      rw [hk _ ((d.T:ℚ)/S*(_ / (1+_))) _,
        mul_comm (bhi _ _), ← mul_sub] at h₅
      rw [show (blo ((i:ℚ)/n) ((d.t:ℚ)/S) * ((2:ℕ)/((1:ℕ):ℚ))) =
        2*blo ((i:ℚ)/n) ((d.t:ℚ)/S) by push_cast;ring] at h₄
      rw [h₄,h₅,round_max,round_max,round_min d.L _ _ _ _ _ (by positivity) (by positivity)]
    · rw [round_max]

theorem NatRange.arg_eq (d : NatRange) (ht : d.t ≤ d.T) (ht' : 2*d.T ≤ 1000000000)
    (hb : d.b ≤ d.B) {n i j : ℕ} (hn : 0<n) (hi : i ≤ j) (hj : j ≤ 2*n) :
    d.arg n i j = ⌊d.r.L * G ((i:ℚ)/n) ((j:ℚ)/n) d.r.t d.r.T d.r.b d.r.B * 1000000000⌋₊ := by
  rw [arg_core d ht ht' hb hn hi hj]
  unfold NatRange.r S
  dsimp only
  push_cast
  congr 1
  ring

end Borcea.Exterior
