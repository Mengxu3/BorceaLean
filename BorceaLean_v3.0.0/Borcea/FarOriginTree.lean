import Borcea.FarFiniteBounds
import Borcea.FarFiniteTable

/-!
# Certified outer boxes for the variable separator in §4

The six rational endpoints enclose the three real coordinates
a, T and U. A contraction precedes each leaf test. A failed test
subdivides a coordinate of largest weighted width, keeping the
midpoint in both children.
-/
namespace Borcea.Far.FiniteSplit

structure Box where
  A : ℚ
  B : ℚ
  t : ℚ
  v : ℚ
  x : ℚ
  y : ℚ
  deriving Repr

namespace Box

def initial (m k : ℕ) : Box where
  A := (cut600 m:ℚ)/600
  B := ((m:ℚ)+3)/2
  t := (sepEntry m (k+1):ℚ)/100
  v := (sepEntry m k:ℚ)/100
  x := if k = 0 then (m:ℚ) else 0
  y := m

def contract (m k : ℕ) (b : Box) : Box where
  A := b.A
  B := if k = 0 then b.B else min b.B (((m:ℚ)-b.x)/k+b.v)
  t := if k = 0 then b.t else max b.t (b.A-((m:ℚ)-b.x)/k)
  v := b.v
  x := b.x
  y := min b.y ((m:ℚ)-k*(b.A-b.v))

def bisect (b : Box) : Box × Box :=
  if max (6*(b.v-b.t)) (b.y-b.x) ≤ 3*(b.B-b.A) then
    ({b with B := (b.A+b.B)/2}, {b with A := (b.A+b.B)/2})
  else if b.y-b.x ≤ 6*(b.v-b.t) then
    ({b with v := (b.t+b.v)/2}, {b with t := (b.t+b.v)/2})
  else ({b with y := (b.x+b.y)/2}, {b with x := (b.x+b.y)/2})

def emptyBox (b : Box) : Bool := decide (b.y < b.x ∨ b.B < b.A ∨ b.v < b.t)

def check (m k : ℕ) (test : Box → Bool) : ℕ → Box → Bool
  | 0, b => (b.contract m k).emptyBox || test (b.contract m k)
  | n+1, b =>
    let c := b.contract m k
    c.emptyBox || test c ||
      (check m k test n c.bisect.1 && check m k test n c.bisect.2)

end Box

variable {m k h : ℕ} (d : FiniteSplit m k h) {b : Box}

structure InBox (b : Box) : Prop where
  A : (b.A:ℝ) ≤ d.a
  B : d.a ≤ (b.B:ℝ)
  t : (b.t:ℝ) ≤ d.T
  v : d.T ≤ (b.v:ℝ)
  x : (b.x:ℝ) ≤ d.U
  y : d.U ≤ (b.y:ℝ)
  Apos : 0 < (b.A:ℝ)
  tpos : 1 < (b.t:ℝ)
  sep : (b.v:ℝ) ≤ (b.A:ℝ)-1
  xpos : 0 ≤ (b.x:ℝ)
  ylim : (b.y:ℝ) ≤ (m:ℝ)

theorem initial_inside (hl : d.lo = sep m (k+1)) (hu : d.hi = sep m k) :
    d.InBox (Box.initial m k) := by
  have ha : ((Box.initial m k).A:ℝ) = outerCut m := by
    simp only [Box.initial]
    push_cast
    rw [cut_eq]
    ring
  have ht : ((Box.initial m k).t:ℝ) = d.lo := by
    rw [hl,sep]
    simp only [Box.initial]
    push_cast; rfl
  have hv : ((Box.initial m k).v:ℝ) = d.hi := by
    rw [hu,sep]
    simp only [Box.initial]
    push_cast; rfl
  have hx : ((Box.initial m k).x:ℝ) ≤ d.U ∧ 0 ≤ ((Box.initial m k).x:ℝ) := by
    by_cases hk : k = 0
    · subst k
      simp [Box.initial,U]
    · simpa only [Box.initial,if_neg hk,Rat.cast_zero] using And.intro d.U_nonneg (le_refl (0:ℝ))
  have hy : d.U ≤ (m:ℝ) := by unfold U; exact sub_le_self _ (by positivity)
  have hp : 0 < outerCut m := by linarith [d.T_gt,d.Thi,d.hi_le]
  refine ⟨ha.trans_le d.high,?_,ht.trans_le d.Tlo,d.Thi.trans_eq hv.symm,hx.1,?_,
    hp.trans_eq ha.symm,d.lo_gt.trans_eq ht.symm,?_,hx.2,?_⟩
  · simp only [Box.initial]
    push_cast
    linarith [d.outer]
  · simpa [Box.initial] using hy
  · rw [hv,ha]; exact d.hi_le
  · simp [Box.initial]

theorem InBox.not_empty {d : FiniteSplit m k h} (hb : d.InBox b) :
    b.emptyBox = false := by
  have h₁ : b.x ≤ b.y := by exact_mod_cast hb.x.trans hb.y
  have h₂ : b.A ≤ b.B := by exact_mod_cast hb.A.trans hb.B
  have h₃ : b.t ≤ b.v := by exact_mod_cast hb.t.trans hb.v
  simp [Box.emptyBox,not_lt.mpr h₁,not_lt.mpr h₂,not_lt.mpr h₃]

theorem InBox.contract {d : FiniteSplit m k h} (hb : d.InBox b) :
    d.InBox (b.contract m k) := by
  have hy : d.U ≤ (m:ℝ)-k*((b.A:ℝ)-b.v) :=
    d.U_upper.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub hb.A hb.v) (Nat.cast_nonneg _)) _)
  have hu : d.U ≤ ((b.contract m k).y:ℝ) := by
    simp only [Box.contract]
    push_cast
    exact le_min hb.y hy
  have hm : ((b.contract m k).y:ℝ) ≤ m := by
    simp only [Box.contract]
    push_cast
    exact (min_le_left _ _).trans hb.ylim
  refine ⟨hb.A,?_,?_,hb.v,hb.x,hu,hb.Apos,?_,hb.sep,hb.xpos,hm⟩
  · by_cases hk : k = 0
    · simpa only [Box.contract,if_pos hk] using hb.B
    have hp : 0 < (k:ℝ) := by positivity
    simp only [Box.contract,if_neg hk]
    push_cast
    refine le_min hb.B ?_
    rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    linarith only [d.U_upper,hb.x,mul_le_mul_of_nonneg_left hb.v hp.le]
  · by_cases hk : k = 0
    · simpa only [Box.contract,if_pos hk] using hb.t
    have hp : 0 < (k:ℝ) := by positivity
    simp only [Box.contract,if_neg hk]
    push_cast
    refine max_le hb.t ?_
    rw [sub_le_comm,le_div_iff₀ hp]
    linarith only [d.U_upper,hb.x,mul_le_mul_of_nonneg_left hb.A hp.le]
  · by_cases hk : k = 0
    · simpa only [Box.contract,if_pos hk] using hb.tpos
    simp only [Box.contract,if_neg hk]
    push_cast
    exact hb.tpos.trans_le (le_max_left _ _)

theorem InBox.bisect {d : FiniteSplit m k h} (hb : d.InBox b) :
    d.InBox b.bisect.1 ∨ d.InBox b.bisect.2 := by
  unfold Box.bisect
  split
  · rcases le_total d.a (↑((b.A+b.B)/2:ℚ):ℝ) with hl | hr
    · exact Or.inl {hb with B := hl}
    · have hm : (b.A:ℝ) ≤ (↑((b.A+b.B)/2:ℚ):ℝ) := by
        push_cast; linarith [hb.A,hb.B]
      exact Or.inr {hb with A := hr, Apos := hb.Apos.trans_le hm, sep := hb.sep.trans (sub_le_sub hm le_rfl)}
  split
  · rcases le_total d.T (↑((b.t+b.v)/2:ℚ):ℝ) with hl | hr
    · have hm : (↑((b.t+b.v)/2:ℚ):ℝ) ≤ (b.v:ℝ) := by
        push_cast; linarith [hb.t,hb.v]
      exact Or.inl {hb with v := hl, sep := hm.trans hb.sep}
    · have hm : (b.t:ℝ) ≤ (↑((b.t+b.v)/2:ℚ):ℝ) := by
        push_cast; linarith [hb.t,hb.v]
      exact Or.inr {hb with t := hr, tpos := hb.tpos.trans_le hm}
  · rcases le_total d.U (↑((b.x+b.y)/2:ℚ):ℝ) with hl | hr
    · have hm : (↑((b.x+b.y)/2:ℚ):ℝ) ≤ (b.y:ℝ) := by
        push_cast; linarith [hb.x,hb.y]
      exact Or.inl {hb with y := hl, ylim := hm.trans hb.ylim}
    · have hm : (b.x:ℝ) ≤ (↑((b.x+b.y)/2:ℚ):ℝ) := by
        push_cast; linarith [hb.x,hb.y]
      exact Or.inr {hb with x := hr, xpos := hb.xpos.trans hm}

theorem check_sound {test : Box → Bool} {goal : Prop} {depth : ℕ}
    (leaf : ∀ c, d.InBox c → test c = true → goal)
    (ok : Box.check m k test depth b = true) (hb : d.InBox b) : goal := by
  induction depth generalizing b with
  | zero =>
    rw [Box.check,hb.contract.not_empty,Bool.false_or] at ok
    exact leaf _ hb.contract ok
  | succ n ih =>
    rw [Box.check] at ok
    rw [hb.contract.not_empty,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with hl | ⟨h₁,h₂⟩
    · exact leaf _ hb.contract hl
    rcases hb.contract.bisect with hx | hx
    · exact ih h₁ hx
    · exact ih h₂ hx

end Borcea.Far.FiniteSplit
