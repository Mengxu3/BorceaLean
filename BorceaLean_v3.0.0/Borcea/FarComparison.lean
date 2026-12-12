import Borcea.FarBridgeBound
import Borcea.FarNearRadius
import Borcea.FarPolarBoundary
import Borcea.FarPairFinite
import Borcea.FarOriginBound
import Borcea.FarFiniteCover

/-! A finite-degree witness consists of a modulus interval, a bound on
the interpolation error and a disk comparison for the rank polynomial.
Every argument is an explicit inequality. -/
namespace Borcea.Far
noncomputable section
variable {m k h : ℕ}

/-- The case of zero near factors has constant value one. -/
def DiskBound (h k : ℕ) (R S L : ℝ) : Prop :=
  if k = 0 then L ≤ 1 else
    (∀ w : ℂ, ‖w‖ ≤ R → (intercept h k).eval w ≠ 0) ∧
    (∀ w : ℂ, ‖w‖ = R → L ≤ ‖(intercept h k).eval w‖ - S*‖(slope h k).eval w‖)

theorem DiskBound.apply {R S L : ℝ} (hb : DiskBound h k R S L)
    (z : Fin k → ℂ) (hr : ∀ i, ‖z i‖ ≤ R)
    (hs : ∀ i, (∀ j, j ≤ i) → ‖z i‖ ≤ S) : L ≤ ‖B h z‖ := by
  cases k with
  | zero => simpa [B_empty,DiskBound] using hb
  | succ k =>
    let p : Equiv.Perm (Fin (k+1)) := Equiv.swap 0 (Fin.last k)
    have hp : p 0 = Fin.last k := Equiv.swap_apply_left _ _
    have he : B h (fun i => z (p i)) = B h z := by
      unfold B
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg ((1-(t:ℂ))^h * ·) (Equiv.prod_comp p (fun i => 1-(t:ℂ)*z i))
    simp only [DiskBound,Nat.succ_ne_zero,if_false] at hb
    rw [← he]
    exact lower_one _ ((norm_nonneg _).trans (hr 0)) (fun i => hr (p i.succ))
      (by rw [hp]; exact hs _ Fin.le_last) hb.1 hb.2

namespace FiniteSplit
variable (d : FiniteSplit m k h)

def err := d.V/2 * errorFactor m k h d.W d.ω (1/(h:ℝ)+d.V/d.ω^2)

theorem Zstar_norm :
    ((h:ℝ)+1)*‖1-d.ξ‖*‖d.Zstar‖ = ((m:ℝ)+1)*‖B h d.z‖ := by
  have hn := norm_pos_iff.mp d.delta_pos
  have he : ((h:ℂ)+1)*(1-d.ξ)*d.Zstar = ((m:ℂ)+1)*B h d.z := by
    unfold Zstar B
    field_simp
  have hh : ‖(h:ℂ)+1‖ = (h:ℝ)+1 := by simpa using Complex.norm_natCast (h+1)
  have hm : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
  simpa only [norm_mul,hh,hm] using congrArg norm he

/-- Numerical inequality for a single modulus portion, allowing rational
bounds R, S and F obtained by directed rounding. -/
theorem compare {δ Δ R S L F : ℝ} (hδ : 0 < δ)
    (hl : δ ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ Δ)
    (hr : d.R δ ≤ R) (hs : d.S δ ≤ S)
    (he : ‖d.Z-d.Z0‖ ≤ F) (hb : DiskBound h k R S L)
    (hc : (farM m (outerCut m)+d.Cbound δ+F)*((h:ℝ)+1)*Δ < (m+1)*L) :
    farM m (outerCut m) < ‖d.Z‖ := by
  by_contra! hz
  have hd := hb.apply d.z (fun i => (d.z_le_R hδ hl i).trans hr)
    (fun i hi => (d.z_le_S hδ hl i hi).trans hs)
  have ht : ‖d.Zstar‖ ≤ farM m (outerCut m)+d.Cbound δ+F := by
    have h₁ := norm_sub_norm_le d.Zstar d.Z0
    have h₂ := norm_sub_norm_le d.Z0 d.Z
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,he,hz,d.bridge_bound hδ hl]
  have hi := mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht)
  linarith only [hc, d.Zstar_norm, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (h:ℝ)+1),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m:ℝ)+1)]

def Verified : Prop :=
  ∃ δ Δ R S L F, 0 < δ ∧ δ ≤ ‖1-d.ξ‖ ∧ ‖1-d.ξ‖ ≤ Δ ∧ d.R δ ≤ R ∧ d.S δ ≤ S ∧
    ‖d.Z-d.Z0‖ ≤ F ∧ DiskBound h k R S L ∧
    (farM m (outerCut m)+d.Cbound δ+F)*((h:ℝ)+1)*Δ < (m+1)*L

theorem Verified.sound {d : FiniteSplit m k h} (ok : d.Verified) :
    farM m (outerCut m) < ‖d.Z‖ := by
  obtain ⟨δ,Δ,R,S,L,F,hδ,hl,hu,hr,hs,he,hb,hc⟩ := ok
  exact d.compare hδ hl hu hr hs he hb hc

end FiniteSplit

theorem finite_exclusion (s : Residual m) (hm : 6 ≤ m) (hu : m ≤ 79)
    (check : ∀ k h, ∀ d : FiniteSplit m k h, k < lastRank m →
      d.lo = sep m (k+1) → d.hi = sep m k → d.Verified) : s.a < outerCut m := by
  by_contra! ha
  obtain ⟨k,h,d,e,hk,hl,hi,he,hb,hw⟩ := exists_finite_split s hm hu ha
  have hc : 2 < outerCut m := by
    have hh : (2:ℝ) < d.lo+1 := by linarith [d.lo_gt]
    linarith [d.Tlo,d.Thi,d.hi_le]
  have hh := (check k h d hk hl hi).sound
  rw [d.Z_eq s e he hb hw] at hh
  exact (not_le.mpr hh) (s.far_origin hm hc ha)

end
end Borcea.Far
