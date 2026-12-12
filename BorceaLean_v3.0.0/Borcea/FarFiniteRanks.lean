import Borcea.FarFiniteCover
import Borcea.FarOriginBound

/-!
# The 544 ranks in the finite verification

The list is derived from the same integer table used to prove separation.
The count is diagnostic. The coverage proof needs only list membership.
-/
namespace Borcea.Far
noncomputable section
variable {m k h : ℕ}

def finiteRanks : List (ℕ × ℕ) :=
  (List.range 74).flatMap fun i =>
    let m := i+6
    ((List.range (lastRank m)).filter (fun k =>
      decide (k * cut600 m ≤ 600*m + k*(6*sepEntry m k)))).map (fun k => (m,k))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem rank_count : finiteRanks.length = 544 := by decide +kernel

theorem FiniteSplit.mem_ranks (d : FiniteSplit m k h) (hm : 6 ≤ m) (hu : m ≤ 79)
    (hk : k < lastRank m) (he : d.hi = sep m k) : (m,k) ∈ finiteRanks := by
  have hb := d.rank_budget
  rw [he,sep] at hb
  have hv : (k:ℝ) * (cut600 m:ℝ) ≤ 600*m + (k:ℝ)*(6*(sepEntry m k:ℝ)) := by
    rw [cut_eq]
    linarith only [hb]
  have hi : k * cut600 m ≤ 600*m + k*(6*sepEntry m k) := by exact_mod_cast hv
  apply List.mem_flatMap.mpr
  refine ⟨m-6,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hm]
  exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,decide_eq_true hi⟩,rfl⟩

/-- Initial box for the finite arithmetic in Section 4. -/
theorem FiniteSplit.initial_box (d : FiniteSplit m k h) :
    outerCut m ≤ d.a ∧ d.a ≤ ((m:ℝ)+3)/2 ∧ d.lo ≤ d.T ∧ d.T ≤ d.hi ∧
    0 ≤ d.U ∧ d.U ≤ m ∧ (k=0 → d.U = m) ∧ d.U ≤ (m:ℝ)-k*(d.a-d.T) := by
  refine ⟨d.high,by linarith [d.outer],d.Tlo,d.Thi,d.U_nonneg,?_,?_,d.U_upper⟩
  · exact sub_le_self _ (by positivity)
  · intro hk
    subst k
    simp [FiniteSplit.U]

/-- The external verifier's finite obligation, stated with the exact
complex integral and without a floating-point assumption. -/
theorem finite_cut_of_ranks (r : Residual m) (hm : 6 ≤ m) (hu : m ≤ 79)
    (check : ∀ k h, (m,k) ∈ finiteRanks → ∀ d : FiniteSplit m k h,
      d.lo = sep m (k+1) → d.hi = sep m k → farM m (outerCut m) < ‖d.Z‖) :
    r.a < outerCut m := by
  by_contra! ha
  obtain ⟨k,h,d,e,hk,hl,hhi,he,hb,hw⟩ := exists_finite_split r hm hu ha
  have ht := check k h (d.mem_ranks hm hu hk hhi) d hl hhi
  have hp : 2 < outerCut m := by linarith [d.lo_gt,d.Tlo,d.Thi,d.hi_le]
  rw [d.Z_eq r e he hb hw] at ht
  exact (not_lt.mpr (r.far_origin hm hp ha)) ht

end
end Borcea.Far
