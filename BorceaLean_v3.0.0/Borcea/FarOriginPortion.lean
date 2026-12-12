import Borcea.FarOriginTree
import Borcea.FarOriginBox

/-!
# Rational data for one rank box and its modulus subintervals

The lower endpoint uses the smaller of the radial and projection
estimates. The inside recursion can discard a modulus subinterval
whose upper bound for the variance is negative.
-/
namespace Borcea.Far.FiniteSplit
namespace Box

def om (b : Box) : ℚ := b.y/b.t
def r (b : Box) (h : ℕ) : ℚ := b.om/h
def sig (b : Box) : ℚ := 1+b.B/b.t
def p (b : Box) : ℕ := ⌊b.om/b.sig⌋₊

def Vmax (b : Box) (h : ℕ) (δ Δ : ℚ) : ℚ :=
  (b.p:ℚ)*b.sig^2+(b.om-b.p*b.sig)^2 - (h:ℚ)*(max 0 (max (δ-1) (1-Δ)))^2

def Qmax (b : Box) : ℚ :=
  max (b.y/b.A) (if b.A ≤ b.y then 1/2+(b.y^2-b.A^2)/(2*b.t^2) else 0)

def deltaLo (b : Box) (h : ℕ) : ℚ := 1-min (b.r h) (b.Qmax/h)
def deltaHi (b : Box) (h : ℕ) : ℚ := 1+b.r h

def portion (b : Box) (h : ℕ) (test : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, δ, Δ => decide (b.Vmax h δ Δ < 0) || test δ Δ
  | n+1, δ, Δ => decide (b.Vmax h δ Δ < 0) || test δ Δ ||
    (portion b h test n δ ((δ+Δ)/2) && portion b h test n ((δ+Δ)/2) Δ)

end Box

namespace InBox
variable {m k h : ℕ} {d : FiniteSplit m k h} {b : Box} (hb : d.InBox b)

include hb

theorem om_bound : d.ω ≤ (b.om:ℝ) := by
  rw [Box.om,Rat.cast_div]
  exact d.ω_box (zero_lt_one.trans hb.tpos) hb.t hb.y

theorem r_bound : d.ρ ≤ (b.r h:ℝ) := by
  simp only [Box.r,Rat.cast_div,Rat.cast_natCast]
  exact div_le_div_of_nonneg_right hb.om_bound (by positivity)

theorem V_bound {δ Δ : ℚ} (hl : (δ:ℝ) ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ (Δ:ℝ)) :
    d.V ≤ (b.Vmax h δ Δ:ℝ) := by
  simp only [Box.Vmax,Box.sig,Box.om]
  push_cast
  exact d.V_box (zero_lt_one.trans hb.tpos) hb.B hb.t hb.y hl hu b.p

theorem delta_bounds : (b.deltaLo h:ℝ) ≤ ‖1-d.ξ‖ ∧ ‖1-d.ξ‖ ≤ (b.deltaHi h:ℝ) := by
  simpa [Box.deltaLo,Box.deltaHi,Box.r,Box.om,Box.Qmax,apply_ite] using
    d.delta_box hb.Apos (zero_lt_one.trans hb.tpos) hb.A hb.t hb.y

theorem Vmax_nonneg {δ Δ : ℚ} (hl : (δ:ℝ) ≤ ‖1-d.ξ‖) (hu : ‖1-d.ξ‖ ≤ (Δ:ℝ)) :
    0 ≤ b.Vmax h δ Δ := by
  have hv : 0 ≤ d.V := variance_nonneg d.x d.ξ
  exact Rat.cast_nonneg.mp (hv.trans (hb.V_bound hl hu))

/-- Closed children cover all separations, including their common midpoint. -/
theorem portion_sound {test : ℚ → ℚ → Bool} {depth : ℕ} {goal : Prop}
    (leaf : ∀ δ Δ : ℚ, (δ:ℝ) ≤ ‖1-d.ξ‖ → ‖1-d.ξ‖ ≤ (Δ:ℝ) →
      0 ≤ b.Vmax h δ Δ → test δ Δ = true → goal)
    (ok : b.portion h test depth (b.deltaLo h) (b.deltaHi h) = true) : goal := by
  suffices ht : ∀ n (δ Δ : ℚ), (δ:ℝ) ≤ ‖1-d.ξ‖ → ‖1-d.ξ‖ ≤ (Δ:ℝ) →
      b.portion h test n δ Δ = true → goal from
    ht depth _ _ hb.delta_bounds.1 hb.delta_bounds.2 ok
  intro n
  induction n with
  | zero =>
    intro δ Δ hl hu hd
    have hv := hb.Vmax_nonneg hl hu
    simp only [Box.portion,not_lt.mpr hv,decide_false,Bool.false_or] at hd
    exact leaf δ Δ hl hu hv hd
  | succ n ih =>
    intro δ Δ hl hu hd
    have hv := hb.Vmax_nonneg hl hu
    simp only [Box.portion,not_lt.mpr hv,decide_false,Bool.false_or,
      Bool.or_eq_true,Bool.and_eq_true] at hd
    rcases hd with ho | ⟨h₁,h₂⟩
    · exact leaf δ Δ hl hu hv ho
    rcases le_total ‖1-d.ξ‖ (↑((δ+Δ)/2:ℚ):ℝ) with he | he
    · exact ih _ _ hl he h₁
    · exact ih _ _ he hu h₂

end InBox
end Borcea.Far.FiniteSplit
