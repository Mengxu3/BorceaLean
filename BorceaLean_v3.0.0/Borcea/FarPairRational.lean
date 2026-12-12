import Borcea.FarPairClip
import Mathlib.Data.Rat.BigOperators

/-! Rational version of the clipped bound in the finite separator test. -/

namespace Borcea.Far
open Finset

def cMomentQ (h r : ℕ) :=
  let b := ((h:ℚ)-2)/h
  ∑ l ∈ range (r+1), (r.choose l:ℚ)*b^(r-l)*(1-b)^l*(2/(l+2:ℚ))

def eMomentQ (h r : ℕ) :=
  let b := ((h:ℚ)-2)/h
  2*b^r/(((r:ℚ)+1)*((r:ℚ)+2))

def endpointQ (m k h : ℕ) (W ω : ℚ) (moment : ℕ → ℕ → ℚ) :=
  ∑ i ∈ range (k+1), ∑ r ∈ range (h-2+1),
    ((k.choose i:ℚ)*W^i)*(((h-2).choose r:ℚ)*(ω/((h:ℚ)-2))^r*moment h r) /
      (m.choose (2+i+r):ℚ)

def clipQ (h : ℕ) (ω Vmax total second : ℚ) :=
  if ω = 0 then 0 else
    let c := total - second
    let A := total - c/h
    let v := if c = 0 then Vmax else min Vmax (A*ω^2/(2*c))
    v*(A-c*v/ω^2)/2

def clippedQ (m k h : ℕ) (W ω Vmax : ℚ) :=
  clipQ h ω Vmax (endpointQ m k h W ω cMomentQ) (endpointQ m k h W ω eMomentQ)

variable {m k h : ℕ} {W ω Vmax : ℚ}

theorem cast_cMomentQ (h r : ℕ) : (cMomentQ h r : ℝ) = cMoment h r := by
  unfold cMomentQ cMoment
  simp only [Rat.cast_sum]
  push_cast
  rfl

theorem cast_eMomentQ (h r : ℕ) : (eMomentQ h r : ℝ) = eMoment h r := by
  unfold eMomentQ eMoment
  push_cast
  rfl

theorem cast_endpointQ₀ (m k h : ℕ) (W ω : ℚ) :
    (endpointQ m k h W ω cMomentQ : ℝ) = errorFactor m k h W ω 0 := by
  unfold endpointQ errorFactor chordWeight mix
  simp only [Rat.cast_sum, sub_zero, one_mul, zero_mul, add_zero]
  push_cast
  simp_rw [cast_cMomentQ]

theorem cast_endpointQ₁ (m k h : ℕ) (W ω : ℚ) :
    (endpointQ m k h W ω eMomentQ : ℝ) = errorFactor m k h W ω 1 := by
  unfold endpointQ errorFactor chordWeight mix
  simp only [Rat.cast_sum, sub_self, one_mul, zero_mul, zero_add]
  push_cast
  simp_rw [cast_eMomentQ]

theorem cast_clippedQ (m k h : ℕ) (W ω Vmax : ℚ) :
    (clippedQ m k h W ω Vmax : ℝ) = clipped m k h W ω Vmax := by
  unfold clippedQ clipQ clipped
  simp only [← cast_endpointQ₀, ← cast_endpointQ₁, apply_ite (fun z : ℚ => (z:ℝ)),
    ← Rat.cast_sub, Rat.cast_eq_zero]
  split_ifs <;> push_cast <;> rfl

theorem FiniteSplit.interpolation_rational (d : FiniteSplit m k h)
    (hW : d.W ≤ (W:ℝ)) (hw : d.ω ≤ (ω:ℝ)) (hV : d.V ≤ (Vmax:ℝ)) :
    ‖d.Z-d.Z0‖ ≤ (clippedQ m k h W ω Vmax : ℝ) := by
  rw [cast_clippedQ]
  exact d.interpolation_clipped hW hw hV

end Borcea.Far
