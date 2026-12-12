import Borcea.FarNearRound
import Borcea.FarComparison
import Borcea.FarPairRational
import Borcea.FarOriginPortion
import Borcea.FarCost

/-!
# A rational verifier for a finite rank of Section 4

A proposed disk lower bound may come from any source. A separate
Boolean disk test must prove that bound. The search tree covers all
closed intervals, discarding only inconsistent boxes or a negative
upper bound for the variance.
-/

namespace Borcea.Far.FiniteSplit

abbrev DiskTest := ℕ → ℕ → ℚ → ℚ → ℚ → Bool
abbrev Candidate := ℕ → ℕ → ℚ → ℚ → ℚ

def DiskSound (disk : DiskTest) : Prop :=
  ∀ h k R S L, disk h k R S L = true → DiskBound h k R S L

namespace Box

def err (b : Box) (m k h : ℕ) (δ Δ : ℚ) : ℚ :=
  clippedQ m k h (b.Wup m k) b.om (b.Vmax h δ Δ)

def check_leaf (disk : DiskTest) (candidate : Candidate) (m k h : ℕ)
    (b : Box) (δ Δ : ℚ) : Bool :=
  let R := b.R m k δ
  let S := b.S m k δ
  let L := candidate h k R S
  decide (0 < δ) && disk h k R S L &&
    decide ((cost m + b.C m k h δ + b.err m k h δ Δ) * ((h:ℚ)+1) * Δ < ((m:ℚ)+1)*L)

def check_portions (disk : DiskTest) (candidate : Candidate) (m k h : ℕ) (b : Box) : Bool :=
  b.portion h (check_leaf disk candidate m k h b) 4 (b.deltaLo h) (b.deltaHi h)

def check_rank (disk : DiskTest) (candidate : Candidate) (m k h depth : ℕ) : Bool :=
  check m k (check_portions disk candidate m k h) depth (initial m k)

end Box

variable {m k h : ℕ} (d : FiniteSplit m k h) {b : Box} {disk : DiskTest} {candidate : Candidate}

theorem checked_leaf (hlo : d.lo = sep m (k+1)) (hb : d.InBox b)
    (hdisk : DiskSound disk) (δ Δ : ℚ)
    (hl : (δ:ℝ) ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ (Δ:ℝ))
    (hok : Box.check_leaf disk candidate m k h b δ Δ = true) : d.Verified := by
  simp only [Box.check_leaf,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨hδ,hD⟩,ht⟩ := hok
  refine ⟨δ,Δ,b.R m k δ,b.S m k δ,candidate h k (b.R m k δ) (b.S m k δ),
    b.err m k h δ Δ,by exact_mod_cast hδ,hl,hu,d.R_round hb hδ,d.S_round hlo hb hδ,
    d.interpolation_rational (d.W_round hlo hb) hb.om_bound (hb.V_bound hl hu),
    hdisk _ _ _ _ _ hD,?_⟩
  have ht' := Rat.cast_lt (K:=ℝ) |>.mpr ht
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,cost_eq] at ht'
  refine lt_of_le_of_lt ?_ ht'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add le_rfl (d.C_rat hlo hb hδ)) le_rfl)
      (by positivity)) ((norm_nonneg _).trans hu)

theorem checked_box (hlo : d.lo = sep m (k+1)) (hb : d.InBox b)
    (hdisk : DiskSound disk)
    (hcheck : Box.check_portions disk candidate m k h b = true) : d.Verified := by
  apply hb.portion_sound _ hcheck
  exact fun δ Δ hl hu _ ht => d.checked_leaf hlo hb hdisk δ Δ hl hu ht

theorem checked_rank (hlo : d.lo = sep m (k+1)) (hhi : d.hi = sep m k)
    (hdisk : DiskSound disk) {depth : ℕ}
    (hcheck : Box.check_rank disk candidate m k h depth = true) : d.Verified := by
  apply d.check_sound _ hcheck (d.initial_inside hlo hhi)
  exact fun _ hb ht => d.checked_box hlo hb hdisk ht

end Borcea.Far.FiniteSplit
