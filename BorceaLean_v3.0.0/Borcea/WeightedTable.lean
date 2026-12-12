import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Borcea.WeightedNodeCode
import Borcea.CentralExp

/-! # Certified values of the inverse hyperbolic tangent and the disk radius

The mesh has ninety positive nodes. The same directed bound on exp
proves both inequalities for the center by changing the sign.
-/
namespace Borcea.Seven.Weighted
open Central Real

private def test (j : ℕ) : Prop :=
  2*arcLo j ≤ 320000000000 ∧
  expUp (2*arcLo j) 0 * (100-j) ≤ 10000000000*(100+j) ∧
  expUp 0 (2*arcHi j) * (100+j) ≤ 10000000000*(100-j) ∧
  expUp 0 (2*radHi j) * 10000 ≤ 10000000000*(10000-j^2)

private instance (j : ℕ) : Decidable (test j) := by unfold test; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem table : ∀ i : Fin 90, test (i.val+1) := by decide +kernel

private noncomputable abbrev val (n : ℕ) : ℝ := n / 10000000000

set_option maxHeartbeats 1500000 in
theorem log_bounds {j : ℕ} (hj : j ≤ 90) :
    let x := (j:ℝ)/100
    val (arcLo j) ≤ log ((1+x)/(1-x))/2 ∧ log ((1+x)/(1-x))/2 ≤ val (arcHi j) ∧
    -log (1-x^2)/2 ≤ val (radHi j) := by
  by_cases hz : j = 0
  · subst j
    rw [show arcLo 0 = 0 by decide +kernel, show arcHi 0 = 0 by decide +kernel, show radHi 0 = 0 by decide +kernel]
    norm_num [val]
  have hj' : j ≤ 100 := by omega
  have hj'' : j^2 ≤ 10000 := by simpa using Nat.pow_le_pow_left hj' 2
  have hx : (j:ℝ) ≤ 90 := by exact_mod_cast hj
  have he : 0 < 100-(j:ℝ) := by linarith
  have hf : 0 < 100+(j:ℝ) := by positivity
  have h : test j := by
    convert table ⟨j-1, by omega⟩ using 1
    dsimp
    omega
  obtain ⟨h0,h1,h2,h3⟩ := h
  let x := (j:ℝ)/100
  have hx' : 0 ≤ x := by unfold x; positivity
  have hx'' : x < 1 := by unfold x; linarith
  have hi : 0 < 1-x^2 := by nlinarith
  have heq : (1+x)/(1-x) = (100+(j:ℝ))/(100-j) := by
    have : 0 < 1-x := by linarith
    field_simp
    unfold x
    ring
  have ha : 0 < (1+x)/(1-x) := by rw [heq]; positivity
  change val (arcLo j) ≤ log ((1+x)/(1-x))/2 ∧
    log ((1+x)/(1-x))/2 ≤ val (arcHi j) ∧ -log (1-x^2)/2 ≤ val (radHi j)
  refine ⟨?_,?_,?_⟩
  · have hl := expUp_bound (n := 0) (p := 2*arcLo j)
      (x := val (arcLo j)*2) h0 (by unfold val; push_cast; exact le_of_eq (by ring))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← exp_le_exp, exp_log ha,heq]
    refine hl.trans ?_
    rw [div_le_div_iff₀ (by norm_num) he]
    have h1' := Nat.cast_le (α:=ℝ) |>.mpr h1
    rw [Nat.cast_mul,Nat.cast_sub hj',Nat.cast_mul,Nat.cast_add] at h1'
    push_cast at h1'
    rwa [mul_comm ((100:ℝ)+j)]
  · have hh := negExp_bound (n := 2*arcHi j) (x := val (arcHi j)*2)
      (by unfold val;push_cast;exact le_of_eq (by ring))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← neg_le_neg_iff, ← exp_le_exp,exp_neg (log _),
      exp_log ha,heq,inv_div]
    refine hh.trans ?_
    rw [div_le_div_iff₀ (by norm_num) hf]
    have h2' := Nat.cast_le (α:=ℝ) |>.mpr h2
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj'] at h2'
    push_cast at h2'
    rwa [mul_comm ((100:ℝ)-j)]
  · have hr := negExp_bound (n := 2*radHi j) (x := val (radHi j)*2)
      (by unfold val;push_cast;exact le_of_eq (by ring))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),neg_le, ← exp_le_exp, exp_log hi]
    refine hr.trans ?_
    have h3' := Nat.cast_le (α:=ℝ) |>.mpr h3
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj''] at h3'
    push_cast at h3'
    unfold x
    linarith only [h3']

end Borcea.Seven.Weighted
