import Borcea.FarPolarDiag
import Mathlib.Analysis.Complex.AbsMax

/-!
# A disk with one exceptional radius

The maximum modulus principle applied to a quotient gives the
comparison on the closed disk directly, including a non-strict margin.
-/
open Polynomial Metric Borcea.Small
namespace Borcea.Far
noncomputable section

/-- A strict boundary comparison holds on the full disk if the
denominator is zero free there. -/
theorem compare_disk {p q : Polynomial ℂ} {R : ℝ}
    (hp : ∀ w : ℂ, ‖w‖ ≤ R → p.eval w ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖q.eval w‖ < ‖p.eval w‖)
    (w : ℂ) (hw : ‖w‖ ≤ R) : ‖q.eval w‖ < ‖p.eval w‖ := by
  let U := closedBall (0:ℂ) R
  have hu : closure U = U := isClosed_closedBall.closure_eq
  have hn : w ∈ U := by simpa [U,mem_closedBall] using hw
  let g := fun z : ℂ => q.eval z / p.eval z
  have hg : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    rw [hu]
    intro z hz
    exact (((q.hasDerivAt z).differentiableAt).div
      (p.hasDerivAt z).differentiableAt (hp z (by simpa [U,mem_closedBall] using hz))).differentiableWithinAt
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨w,hn⟩ hg
  have he : ‖z‖ = R := by
    rw [frontier_closedBall',mem_sphere,dist_zero_right] at hz
    exact hz
  have h₁ : ‖g z‖ < 1 := by
    rw [show g z = _ from rfl, norm_div,div_lt_one (norm_pos_iff.mpr (hp z he.le))]
    exact hb z he
  have h₂ : ‖g w‖ < 1 := lt_of_le_of_lt (hm (by rw [hu]; exact hn)) h₁
  rw [show g w = _ from rfl, norm_div,div_lt_one (norm_pos_iff.mpr (hp w hw))] at h₂
  exact h₂

/-- Every admissible constant perturbation has the same lower
modulus bound as given by the boundary test. -/
theorem disk_cost {p q : Polynomial ℂ} {R S L : ℝ}
    (hp : ∀ w : ℂ, ‖w‖ ≤ R → p.eval w ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ = R → L ≤ ‖p.eval w‖ - S*‖q.eval w‖)
    {u : ℂ} (hu : ‖u‖ ≤ S)
    (w : ℂ) (hw : ‖w‖ ≤ R) : L ≤ ‖p.eval w + u*q.eval w‖ := by
  by_contra! h
  let c := p.eval w + u*q.eval w
  let f := C c - C u*q
  have he (z : ℂ) : f.eval z = c - u*q.eval z := by simp [f]
  have hm (z : ℂ) (hz : ‖z‖ = R) : ‖f.eval z‖ < ‖p.eval z‖ := by
    rw [he]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_mul]
    change ‖c‖ < L at h
    linarith only [h,hb z hz,mul_le_mul_of_nonneg_right hu (norm_nonneg (q.eval z))]
  have h' := compare_disk hp hm w hw
  rw [he,show c - u*q.eval w = p.eval w by unfold c; ring] at h'
  exact lt_irrefl _ h'

/-- A and B₁ in the manuscript. -/
def slope (h k : ℕ) := C (k:ℂ)⁻¹ * (diag h k).derivative
def intercept (h k : ℕ) := diag h k - X * slope h k
def fixOne (h k : ℕ) (u : ℂ) := intercept h k + C u * slope h k

theorem fixOne_eq (h k : ℕ) (u : ℂ) :
    fixOne h (k+1) u = C ((k:ℂ)+1)⁻¹ *
      (C (k+1:ℂ)*diag h (k+1)+(C u-X)*(diag h (k+1)).derivative) := by
  have hh : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : C ((k:ℂ)+1)⁻¹ * C ((k:ℂ)+1) = 1 := by rw [← C_mul,inv_mul_cancel₀ hh,C_1]
  unfold fixOne intercept slope
  rw [Nat.cast_succ]
  linear_combination -diag h (k+1) * he

theorem fixOne_degree (h k : ℕ) (u : ℂ) :
    (fixOne h (k+1) u).natDegree ≤ k := by
  rw [fixOne_eq,← Nat.cast_succ]
  exact (natDegree_C_mul_le _ _).trans (polar_degree (Nat.succ_pos k) (diag_degree _ _) u)

theorem fixOne_integral (h k : ℕ) (u w : ℂ) :
    (fixOne h (k+1) u).eval w = J (fun t => weight h t * (1-u*(t:ℂ))) k w := by
  rw [fixOne_eq]
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C]
  rw [J_polar (A := weight h) (by unfold weight; fun_prop) k u (diag_integral h (k+1))]
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_comm _ (J _ _ _),← div_eq_mul_inv,div_eq_iff hn, mul_comm _ ((k:ℂ)+1)]
  unfold J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem fixOne_coincidence {h k : ℕ} {r : ℝ} (z : Fin (k+1) → ℂ) (hr : 0 ≤ r)
    (hz : ∀ i : Fin k, ‖z i.succ‖ ≤ r) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ (fixOne h (k+1) (z 0)).eval w = B h z := by
  refine weighted_coincidence (fun i => z i.succ) hr hz
    (A := fun t => weight h t * (1-z 0*(t:ℂ))) (by unfold weight; fun_prop)
    (fixOne_degree _ _ _) (fixOne_integral _ _ _) ?_
  rw [B,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Fin.prod_univ_succ]
  simp only [weight,mul_comm (t:ℂ),mul_assoc]

/-- One selected argument has bound S, with all others bounded by R. -/
theorem lower_one {h k : ℕ} {R S L : ℝ} (z : Fin (k+1) → ℂ)
    (hr : 0 ≤ R) (hz : ∀ i : Fin k, ‖z i.succ‖ ≤ R) (hu : ‖z 0‖ ≤ S)
    (hp : ∀ w : ℂ, ‖w‖ ≤ R → (intercept h (k+1)).eval w ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ = R →
      L ≤ ‖(intercept h (k+1)).eval w‖ - S*‖(slope h (k+1)).eval w‖) :
    L ≤ ‖B h z‖ := by
  obtain ⟨w,hw,he⟩ := fixOne_coincidence (h := h) z hr hz
  rw [← he,fixOne,eval_add,eval_mul,eval_C]
  exact disk_cost hp hb hu w hw

end
end Borcea.Far
