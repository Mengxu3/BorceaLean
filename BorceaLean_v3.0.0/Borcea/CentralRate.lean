import Borcea.CentralMesh
import Borcea.CentralExp

/-! Directed rounding of the maximum degree rate in a finite or
unbounded interval. A zero upper endpoint denotes an unbounded range. -/
namespace Borcea.Central
open Real

private theorem degree_cost (m g : ℕ) :
    rate m ((g:ℝ)/10000000000) ≤ ((m*expUp 0 (m*g):ℕ):ℝ)/10000000000 := by
  rw [rate,Nat.cast_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact expUp_bound (Nat.zero_le _) (by rw [Nat.cast_zero,Nat.cast_mul];exact le_of_eq (by ring))

theorem rateUp_bound {M N g : ℕ} {m G : ℝ} (hM : (M:ℝ) ≤ m) (hN : N = 0 ∨ m ≤ (N:ℝ))
    (hg : (g:ℝ)/10000000000 ≤ G) (hn : 0<N ∨ 0<g) :
    rate m G ≤ (rateUp M N g:ℝ)/10000000000 := by
  have hm := (Nat.cast_nonneg (α:=ℝ) M).trans hM
  have hr : rate m G ≤ rate m ((g:ℝ)/10000000000) :=
    mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hm))) hm
  refine hr.trans ?_
  unfold rateUp
  split
  next h =>
    have hl : 10000000000 ≤ (M:ℝ)*g := by exact_mod_cast h
    exact (rate_left (by positivity) hM (by linarith only [hl])).trans (degree_cost M g)
  next =>
    split
    next h =>
      have hu : (N:ℝ)*g ≤ 10000000000 := by exact_mod_cast h.2
      have hn' := hN.resolve_left h.1.ne'
      exact (rate_right hm hn' (by linarith only [hu])).trans (degree_cost N g)
    next h =>
      have hpos : 0 < g := by
        by_contra! he
        simp only [Nat.le_zero.mp he,Nat.mul_zero,Nat.zero_le,and_true] at h hn
        omega
      refine (rate_middle m (by positivity)).trans ?_
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (Near.div_upper 36800000000000000000 g hpos) (by norm_num))
      push_cast
      exact le_of_eq (by ring)
end Borcea.Central
