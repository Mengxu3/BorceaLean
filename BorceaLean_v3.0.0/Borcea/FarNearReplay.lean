import Borcea.FarNearTree

/-!
# Soundness of the proposed tree

The values at the leaves and the subdivision itself are untrusted.
The proof checks only the arithmetic and the disk test at accepted
leaves. Coverage follows by induction over both trees.
-/
namespace Borcea.Far.FiniteSplit
variable {m k h : ℕ} (d : FiniteSplit m k h) {b : Box} {disk : DiskTest}

set_option maxHeartbeats 500000 in
theorem replay_leaf_sound (hlo : d.lo = sep m (k+1)) (hb : d.InBox b)
    (hdisk : DiskSound disk) {δ Δ : ℚ}
    (hl : (δ:ℝ) ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ (Δ:ℝ)) {n : ℕ}
    (hok : Box.replay_leaf disk m k h b δ Δ n = true) : d.Verified := by
  unfold Box.replay_leaf at hok
  split at hok
  · exact False.elim (not_lt.mpr (hb.Vmax_nonneg hl hu) (of_decide_eq_true hok))
  have hw : 0 ≤ b.Wup m k := Rat.cast_nonneg.mp (d.W_nonneg.trans (d.W_round hlo hb))
  have ho : 0 ≤ b.om := Rat.cast_nonneg.mp
    ((div_nonneg d.U_nonneg d.T_pos.le).trans hb.om_bound)
  simp only [clippedFastQ_eq d.size d.h_three hw ho] at hok
  exact d.checked_leaf (candidate := fun _ _ _ _ => Box.leaf_value n)
    hlo hb hdisk δ Δ hl hu hok

theorem replay_inside_sound (hlo : d.lo = sep m (k+1)) (hb : d.InBox b)
    (hdisk : DiskSound disk) {δ Δ : ℚ}
    (hl : (δ:ℝ) ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ (Δ:ℝ)) {t : Tree ℕ}
    (hok : Box.replay_inside disk m k h b t δ Δ = true) : d.Verified := by
  induction t generalizing δ Δ with
  | leaf n => exact d.replay_leaf_sound hlo hb hdisk hl hu (n:=n) hok
  | split l r il ir =>
    rw [Box.replay_inside,Bool.and_eq_true] at hok
    rcases le_total ‖1-d.ξ‖ (↑((δ+Δ)/2:ℚ):ℝ) with he | he
    · exact il hl he hok.1
    · exact ir he hu hok.2

theorem replay_sound (hlo : d.lo = sep m (k+1)) (hb : d.InBox b)
    (hdisk : DiskSound disk) {t : Plan}
    (hok : Box.replay disk m k h t b = true) : d.Verified := by
  induction t generalizing b with
  | leaf t =>
    rw [Box.replay] at hok
    exact d.replay_inside_sound hlo hb.contract hdisk
      hb.contract.delta_bounds.1 hb.contract.delta_bounds.2 (t:=t) hok
  | split l r il ir =>
    rw [Box.replay] at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨h₁,h₂⟩ := hok
    rcases hb.contract.bisect with hl | hr
    · exact il hl h₁
    · exact ir hr h₂

theorem checked_plan (hlo : d.lo = sep m (k+1)) (hhi : d.hi = sep m k)
    (hdisk : DiskSound disk) {plan : Plan}
    (hcheck : Box.check_plan disk m k h plan = true) : d.Verified :=
  d.replay_sound hlo (d.initial_inside hlo hhi) hdisk (t:=plan) hcheck

end Borcea.Far.FiniteSplit
