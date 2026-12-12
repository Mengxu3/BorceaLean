import Borcea.CriticalRow

/-!
# Interval tests for critical rows

The cubic is written in the Bernstein basis on each interval.
This allows the same two endpoint evaluations and two derivative
evaluations as a derivative enclosure, with no sign cases for
the coefficients. The remaining test is quadratic in the radius.
-/

namespace Borcea.CriticalRow
noncomputable section

def cubic (a b c d t : ℝ) := ((a*t+b)*t+c)*t+d
def slope (a b c t : ℝ) := (3*a*t+2*b)*t+c

/-- Four Bernstein coefficients, scaled to avoid division. -/
def CubicCheck (a b c d l u : ℝ) : Prop :=
  0 ≤ cubic a b c d l ∧ 0 ≤ cubic a b c d u ∧
  0 ≤ 3*cubic a b c d l + slope a b c l*(u-l) ∧
  0 ≤ 3*cubic a b c d u - slope a b c u*(u-l)

theorem CubicCheck.nonneg {a b c d l u t : ℝ} (h : CubicCheck a b c d l u)
    (hl : l ≤ t) (hu : t ≤ u) : 0 ≤ cubic a b c d t := by
  rcases eq_or_lt_of_le (hl.trans hu) with he|he
  · rw [le_antisymm (hu.trans_eq he.symm) hl]
    exact h.1
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hu
  obtain ⟨h₀,h₃,h₁,h₂⟩ := h
  apply nonneg_of_mul_nonneg_left _ (pow_pos (sub_pos.mpr he) 3)
  rw [show cubic a b c d t * (u-l)^3 =
    cubic a b c d l * (u-t)^3 + (3*cubic a b c d l + slope a b c l*(u-l)) * (u-t)^2*(t-l) +
    (3*cubic a b c d u - slope a b c u*(u-l)) * (u-t)*(t-l)^2 + cubic a b c d u * (t-l)^3 by
      unfold cubic slope; ring]
  positivity

def unit (A y W Z B R : ℝ) := 2*A*(W + Z*R - y^2) + B*(1 + A^2-R^2)

theorem unit_nonneg {A y W Z B l u R : ℝ} (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hl : 0 ≤ l) (hr : l ≤ R) (hr' : R ≤ u)
    (h₀ : 0 ≤ unit A y W Z B l) (h₁ : 0 ≤ unit A y W Z B u) :
    0 ≤ unit A y W Z B R := by
  rcases eq_or_lt_of_le (hr.trans hr') with he|he
  · rwa [le_antisymm (hr'.trans_eq he.symm) hr]
  unfold unit at *
  rcases le_total 0 B with hb|hb
  · apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr he)
    have h := mul_nonneg (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hr')) (sub_nonneg.mpr he.le)
    have hlo := sub_nonneg.mpr hr
    have hup := sub_nonneg.mpr hr'
    linear_combination (u-R)*h₀ + (R-l)*h₁ + h
  · have h := mul_nonneg_of_nonpos_of_nonpos hb (show l^2-R^2 ≤ 0 by nlinarith)
    linarith [mul_nonneg (mul_nonneg ha hz) (sub_nonneg.mpr hr)]


/-- A branch checks two cubics in A±R, or a cubic and a quadratic. -/
def Check (A y W Z B l u : ℝ) : Prop :=
  CubicCheck Z (W - A*Z) B (-y^2) (A+l) (A+u) ∧
    ((u ≤ A-1 ∧ CubicCheck (-Z) (W + A*Z) B (-y^2) (A-u) (A-l)) ∨
      (A-1 ≤ l ∧ 0 ≤ unit A y W Z B l ∧ 0 ≤ unit A y W Z B u))

theorem Check.endpoints {A y W Z B l u R : ℝ} (h : Check A y W Z B l u)
    (ha : 0 ≤ A) (hz : 0 ≤ Z) (hl : 0 ≤ l) (hr : l ≤ R) (hr' : R ≤ u) :
    Endpoints A y R (W+Z*R) B := by
  constructor
  · have h₀ := h.1.nonneg (t := A+R) (by linarith) (by linarith)
    unfold cubic at h₀
    linarith
  · rcases h.2 with ⟨hu,h₁⟩|⟨hu,h₁,h₂⟩
    · left
      refine ⟨hr'.trans hu, ?_⟩
      have h₀ := h₁.nonneg (t := A-R) (by linarith) (by linarith)
      unfold cubic at h₀
      linarith
    · exact Or.inr ⟨hu.trans hr, unit_nonneg ha hz hl hr hr' h₁ h₂⟩

def Valid (A y U C V l u : ℝ) : Prop := ∀ R : ℝ, l ≤ R → R ≤ u → Test A y U C V R

variable {A y U C V T L l u m : ℝ}

theorem Valid.leaf (ha : 0 < A) (hv : 0 ≤ V) (hl : 0 ≤ l) (ht : 0 < T)
    (hL : Real.log T ≤ L)
    (hc : Check A y (2*T*(C-V)+T*(1-L)-1) (2*T*V) (2*T*U+2*y) l u) :
    Valid A y U C V l u := by
  intro R hr hr'
  refine ⟨T,L,ht,hL,?_⟩
  rw [show 2*T*(C-V+V*R)+T*(1-L)-1 = 2*T*(C-V)+T*(1-L)-1+2*T*V*R by ring]
  exact hc.endpoints ha.le (by positivity) hl hr hr'

theorem Valid.join (hl : Valid A y U C V l m) (hr : Valid A y U C V m u) :
    Valid A y U C V l u := by
  intro R h h'
  exact (le_total R m).elim (hl R h) (fun hm => hr R hm h')

theorem Valid.row (ha : 0 < A) (hv : 0 ≤ V)
    (hl : 1 < A → Valid A y U C V 0 (A-1))
    (hr : Valid A y U C V |A-1| (A+1)) : CriticalRow A y U C V := by
  apply of_test ha hv
  rcases le_or_gt A 1 with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hr
    rw [max_eq_right (sub_nonneg.mpr he), ← neg_sub A 1]
    exact hr
  · rw [abs_of_pos (sub_pos.mpr he)] at hr
    rw [max_eq_left (sub_nonpos.mpr he.le)]
    exact (hl he).join hr

end
end Borcea.CriticalRow
