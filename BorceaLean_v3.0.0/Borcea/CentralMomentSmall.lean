import Borcea.CentralSmall
import Borcea.CentralRadialCode
import Borcea.CentralKernelRound
import Borcea.ExteriorFastRootSound

/-! Directed rounding of the small-radius second-moment estimate. -/
namespace Borcea.Central.Box
noncomputable section

theorem small_moment {d : Box} {m : ℕ} {r : Residual m} (hd : d.Inside r) :
    val ((min S (S^2/d.b))^2/S - 2*(Exterior.fastRoot (d.b*d.r)+1)) ≤
      (∑ i, ‖reciprocal8 r.a r.w i‖^2)/(m:ℝ) := by
  let n := min S (S^2/d.b)
  let z := Exterior.fastRoot (d.b*d.r)+1
  have ht : val n ≤ 1 := by
    unfold n
    rw [vmin]
    exact (min_le_left _ _).trans (by norm_num [val,S])
  have ha : val n*r.a ≤ 1 := by
    have hn : val n ≤ val (S^2/d.b) := by
      unfold n
      rw [vmin]
      exact min_le_right _ _
    refine (mul_le_mul hn hd.b r.pos.le (vnonneg _)).trans ?_
    have he : ((S^2/d.b:ℕ):ℝ)*d.b ≤ (S:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (S^2) d.b
    unfold val S at *
    push_cast at he
    linarith only [he]
  have hq : val (n^2/S) ≤ (val n)^2 := by
    have he : ((n^2/S:ℕ):ℝ)*S ≤ (n:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (n^2) S
    unfold val S at *
    push_cast at he
    linarith only [he]
  have hroot : Real.sqrt (r.a*(primitiveMean r.a r.w).re) ≤ val z := by
    rw [Real.sqrt_le_iff]
    refine ⟨vnonneg _, (mul_le_mul hd.b hd.re ((vnonneg _).trans hd.l) (vnonneg _)).trans ?_⟩
    have he : (d.b:ℝ)*d.r ≤ (z:ℝ)^2 := by
      unfold z
      rw [Exterior.fastRoot_eq]
      exact_mod_cast (Nat.lt_succ_sqrt' (d.b*d.r)).le
    unfold val
    linarith only [he]
  change val (n^2/S-2*z) ≤ _
  rcases le_total (2*z) (n^2/S) with hz | hz
  · refine le_trans ?_ (r.radial_lower_small (vnonneg n) ht ha)
    unfold val at hq hroot ⊢
    rw [Nat.cast_sub hz,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hq,hroot]
  · rw [Nat.sub_eq_zero_of_le hz]
    norm_num [val]
    positivity

end
end Borcea.Central.Box
