import Borcea.TurnQuad

/-! The weight x is integrated exactly on each interval. Only the
remaining factor is replaced by its mesh upper bound. -/
namespace Borcea.Seven.Turn.Dir

variable {v : Dir} {d : Region} {a u : ℝ} {f : ℝ → ℝ}

private theorem mesh_part (hv : v.Good) (hu : v.low d ≤ u) (hu' : u ≤ 1)
    (ha : rd d.a ≤ a) (hb : a ≤ rd d.b)
    (hc : Continuous f) (hf : ∀ x, 0 ≤ x → f x ^ 2 ≤ quad u x ^ (d.M - 1)) (j : ℕ) :
    (∫ x in (0:ℝ)..v.step a*j, d.M*x*f x) ≤
      (d.M:ℝ)*(v.step a)^2/2 * rd (v.mesh d j) := by
  have hs := v.step_nonneg ((rd_nonneg _).trans ha)
  have hcont : Continuous (fun x : ℝ => d.M*x*f x) := by fun_prop
  induction j with
  | zero => simp [mesh, rd]
  | succ j ih =>
    let K := v.edgeBound (max (v.edge d j) (v.edge d (j+1))) (d.M-1)
    have hj : v.step a*j ≤ v.step a*((j+1:ℕ):ℝ) := by gcongr; omega
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ (v.step a*j)) (hcont.intervalIntegrable _ _)]
    have hi : (∫ x in v.step a*j..v.step a*((j+1:ℕ):ℝ), d.M*x*f x) ≤
        ∫ x in v.step a*j..v.step a*((j+1:ℕ):ℝ), d.M*x*rd K := by
      refine intervalIntegral.integral_mono_on hj (hcont.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro x hx
      have h0 : 0 ≤ x := (mul_nonneg hs (Nat.cast_nonneg j)).trans hx.1
      refine mul_le_mul_of_nonneg_left (edgeBound_upper hv (hf x h0) (quad_nonneg hu' h0) ?_)
        (by positivity)
      refine (quad_between hx.1 hx.2).trans (max_le ?_ ?_)
      · refine (edge_upper hv hu ha hb j).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        exact_mod_cast le_max_left _ _
      · refine (edge_upper hv hu ha hb (j+1)).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        exact_mod_cast le_max_right _ _
    refine (add_le_add ih hi).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id, mesh]
    change _ = _ * rd (v.mesh d j+(2*j+1)*K)
    unfold rd
    push_cast
    ring

theorem mesh_bound (hv : v.Good) (hu : v.low d ≤ u) (hu' : u ≤ 1)
    (ha : rd d.a ≤ a) (hb : a ≤ rd d.b)
    (hc : Continuous f) (hf : ∀ x, 0 ≤ x → f x ^ 2 ≤ quad u x ^ (d.M - 1)) :
    (∫ x in (0:ℝ)..a*v.cos, d.M*x*f x) ≤
      (d.M:ℝ)*(v.step (rd d.b))^2/2 * rd (v.mesh d v.N) := by
  have h := mesh_part hv hu hu' ha hb hc hf v.N
  rw [step_full hv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (rd_nonneg _))
  have hs := v.step_nonneg ((rd_nonneg _).trans ha)
  gcongr
  exact v.step_mono hb

theorem endpoint_bound (hv : v.Good) (hu : v.low d ≤ u) (hu' : u ≤ 1)
    (ha : rd d.a ≤ a) (hb : a ≤ rd d.b) {g : ℝ} (hg : g^2 ≤ quad u (a*v.cos)^d.M) :
    g ≤ rd (v.endpoint d) := by
  have h := edge_upper hv hu ha hb v.N
  rw [step_full hv] at h
  exact edgeBound_upper hv hg (quad_nonneg hu'
    (mul_nonneg ((rd_nonneg _).trans ha) v.cos_nonneg)) h

end Borcea.Seven.Turn.Dir
