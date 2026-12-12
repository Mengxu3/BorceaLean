import Borcea.CentralCoverCode
import Borcea.CentralBox
import Borcea.Coverage

/-! Correctness of the tree replay, including the initial real box. -/
namespace Borcea.Central

variable {A : Type} (test : Box → A → Bool)
  (valid : ∀ {d : Box} {m : ℕ} {r : Residual m}, d.Inside r → ∀ c, test d c = true →
    r.IntegralEstimate)

include valid in
theorem Tree.sound {d : Box} {m : ℕ} {r : Residual m} (hd : d.Inside r)
    (c : Tree A) (hc : Tree.check test d c = true) : r.IntegralEstimate := by
  induction c generalizing d with
  | leaf c => exact valid hd c hc
  | a x u v iu iv =>
    rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hl,hr⟩,hu⟩,hv⟩ := hc
    rcases le_total r.a (val x) with he|he
    · exact iu (d := {d with b := x}) ⟨hd.a,he,hd.l,hd.re,hd.M,hd.N,hd.amin,hr.trans hd.bmax,hd.rmax,
        hd.lower,hd.upper,hd.norm⟩ hu
    · exact iv (d := {d with a := x}) ⟨he,hd.b,hd.l,hd.re,hd.M,hd.N,hd.amin.trans hl,hd.bmax,hd.rmax,
        hd.lower,hd.upper,hd.norm⟩ hv
  | r x u v iu iv =>
    rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨_,hr⟩,hu⟩,hv⟩ := hc
    rcases le_total (primitiveMean r.a r.w).re (val x) with he|he
    · exact iu (d := {d with r := x}) ⟨hd.a,hd.b,hd.l,he,hd.M,hd.N,hd.amin,hd.bmax,hr.trans hd.rmax,
        hd.lower,hd.upper,hd.norm⟩ hu
    · exact iv (d := {d with l := x}) ⟨hd.a,hd.b,he,hd.re,hd.M,hd.N,hd.amin,hd.bmax,hd.rmax,
        hd.lower,hd.upper,hd.norm⟩ hv
  | m x u v iu iv =>
    rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hl,hr⟩,hu⟩,hv⟩ := hc
    rcases le_or_gt m x with he|he
    · exact iu (d := {d with N := x}) ⟨hd.a,hd.b,hd.l,hd.re,hd.M,he,hd.amin,hd.bmax,hd.rmax,
        hd.lower,hr.le.trans hd.upper,hd.norm⟩ hu
    · exact iv (d := {d with M := x+1}) ⟨hd.a,hd.b,hd.l,hd.re,he,hd.N,hd.amin,hd.bmax,hd.rmax,
        hd.lower.trans (hl.trans (Nat.le_succ x)),hd.upper,hd.norm⟩ hv

include valid in
theorem Box.solved {d : Box} {m : ℕ} {r : Residual m} (hd : d.Inside r)
    (hs : d.Solved test) : r.IntegralEstimate := by
  obtain ⟨c,hc⟩ := hs
  exact Tree.sound test valid hd c hc

include valid in
theorem Box.central {N : ℕ} (hN : N ≤ 99999)
    (hs : (⟨3600000000,20000000000,0,9000000000,31,N⟩ : Box).Solved test)
    {m : ℕ} (r : Residual m) (hm : 31 ≤ m) (hm' : m ≤ N)
    (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2) (hu : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    r.IntegralEstimate := by
  have hl : 0 ≤ (primitiveMean r.a r.w).re := by
    have hp := r.pos
    linarith only [r.mean_disk, mul_nonneg hp.le
      (add_nonneg (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  refine Box.solved test valid ?_ hs
  refine ⟨?_,?_,?_,?_,hm,hm',le_rfl,le_rfl,le_rfl,le_rfl,hN,hu⟩
  · norm_num [val]; linarith only [ha]
  · norm_num [val]; linarith only [hb]
  · simpa [val] using hl
  · norm_num [val];linarith only [((primitiveMean r.a r.w).re_le_norm.trans hu)]

end Borcea.Central
