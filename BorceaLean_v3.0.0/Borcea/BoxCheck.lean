import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Closed boxes and the reciprocal moment estimates

The Boolean checker only uses core Lean. A separate proof specifies how its
endpoint data are interpreted and why its test on an entire leaf is sufficient.
No floating point calculations enter either the recursion or the examples.
-/

namespace Borcea.BoxCheck

variable {ι α β : Type}

/-- One pair of endpoints per coordinate. -/
structure Box (ι α : Type) where
  lo : ι → α
  hi : ι → α

/-- Data and mathematical points can have different types. -/
def Inside [LE β] (val : α → β) (b : Box ι α) (x : ι → β) : Prop :=
  ∀ i, val (b.lo i) ≤ x i ∧ x i ≤ val (b.hi i)

variable [DecidableEq ι]

def left (b : Box ι α) (cut : ι × α) : Box ι α :=
  ⟨b.lo, fun i => if i = cut.1 then cut.2 else b.hi i⟩

def right (b : Box ι α) (cut : ι × α) : Box ι α :=
  ⟨fun i => if i = cut.1 then cut.2 else b.lo i, b.hi⟩

/-- Either leaf verification succeeds, or both closed children must pass.
    Exhausting the depth budget never counts as a proof. -/
def check (test : Box ι α → Bool) (cut : Box ι α → ι × α) :
    Nat → Box ι α → Bool
  | 0, b => test b
  | d + 1, b => test b ||
      (check test cut d (left b (cut b)) && check test cut d (right b (cut b)))

/-- Even an inaccurate cut cannot produce a gap in the union. -/
theorem split_cover [LE β] (total : ∀ x y : β, x ≤ y ∨ y ≤ x)
    {val : α → β} {b : Box ι α} {x : ι → β} (hx : Inside val b x)
    (cut : ι × α) :
    Inside val (left b cut) x ∨ Inside val (right b cut) x := by
  rcases total (x cut.1) (val cut.2) with h | h
  · left
    intro i
    refine ⟨(hx i).1, ?_⟩
    by_cases e : i = cut.1
    · subst i
      simpa [left] using h
    · simpa [left, e] using (hx i).2
  · right
    intro i
    refine ⟨?_, (hx i).2⟩
    by_cases e : i = cut.1
    · subst i
      simpa [right] using h
    · simpa [right, e] using (hx i).1

theorem check_sound [LE β] (total : ∀ x y : β, x ≤ y ∨ y ≤ x)
    {val : α → β} {test : Box ι α → Bool} {cut : Box ι α → ι × α}
    {goal : (ι → β) → Prop}
    (localProof : ∀ b, test b = true → ∀ x, Inside val b x → goal x)
    {depth : Nat} {b : Box ι α} (ok : check test cut depth b = true)
    (x : ι → β) (hx : Inside val b x) : goal x := by
  induction depth generalizing b with
  | zero => exact localProof b ok x hx
  | succ d ih =>
    rw [check, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with passed | ⟨l, r⟩
    · exact localProof b passed x hx
    · rcases split_cover total hx (cut b) with hl | hr
      · exact ih l hl
      · exact ih r hr

end Borcea.BoxCheck

namespace Borcea.BoxCheck

/-- Integer polynomial in the power basis, allowing leading zeroes. -/
structure Quartic where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int
  c₄ : Int

namespace Quartic

/-- The coefficients after the substitution
    X = (a L + b R) / (L + R), with the denominator cleared to power four.
    These are the Bernstein coefficients times positive binomial factors. -/
def edge (p : Quartic) (a : Int) : Int :=
  p.c₀ + p.c₁*a + p.c₂*a^2 + p.c₃*a^3 + p.c₄*a^4

def side (p : Quartic) (a b : Int) : Int :=
  4*p.c₀ + p.c₁*(3*a+b) + 2*p.c₂*(a^2+a*b) +
  p.c₃*(a^3+3*a^2*b) + 4*p.c₄*a^3*b

def middle (p : Quartic) (a b : Int) : Int :=
  6*p.c₀ + 3*p.c₁*(a+b) + p.c₂*(a^2+4*a*b+b^2) +
  3*p.c₃*(a^2*b+a*b^2) + 6*p.c₄*a^2*b^2

/-- The one-dimensional specialization uses one coordinate labelled by (). -/
def test (p : Quartic) (box : Box Unit Int) : Bool :=
  let a := box.lo ()
  let b := box.hi ()
  decide (a < b ∧ 0 < p.edge a ∧ 0 < p.side a b ∧ 0 < p.middle a b ∧
    0 < p.side b a ∧ 0 < p.edge b)

def midpoint (box : Box Unit Int) : Unit × Int :=
  ((), (box.lo () + box.hi ()) / 2)

def verify (p : Quartic) (a b : Int) : Bool :=
  check p.test midpoint 3 ⟨fun _ => a, fun _ => b⟩

end Quartic

/-- Reciprocal moment lemma. Both parameters are in thousandths.
    The input is 1000 times the absolute value of h, with sign s. -/
def cubic (z A s : Int) : Quartic :=
  ⟨5000000*z, -5000*(s*z+A), 4850*s, 1, 0⟩

/-- For the second pair the input is 1000 times u. -/
def quartic (z A : Int) : Quartic :=
  let t := 1000000 + z^2
  ⟨t^2 + 4850000*t - 2000000*z^2 - 10000000000*A,
   10000000000, -2*t-4850000, 0, 1⟩

def checkRow (z A : Int) : Bool :=
  (cubic z A (-1)).verify 0 z && (cubic z A 1).verify 0 z &&
  (quartic z A).verify (1000-z) (1000+z) && (quartic 1500 A).verify 500 2500

/-- Rows for degrees m = 6…9, 10…15 and m ≥ 16, respectively. -/
def Row (z A : Int) : Prop :=
  (z = 760 ∧ A = 1092) ∨ (z = 810 ∧ A = 1104) ∨ (z = 880 ∧ A = 1120)

theorem rows_verified {z A : Int} (row : Row z A) : checkRow z A = true := by
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

namespace Quartic

noncomputable def eval (p : Quartic) (x : ℝ) : ℝ :=
  p.c₀ + p.c₁*x + p.c₂*x^2 + p.c₃*x^3 + p.c₄*x^4

private theorem bernstein (p : Quartic) (a b : ℤ) (L R : ℝ) :
    let D := L + R
    let Y := a*L + b*R
    (p.edge a : ℝ)*L^4 + (p.side a b : ℝ)*L^3*R +
    (p.middle a b : ℝ)*L^2*R^2 + (p.side b a : ℝ)*L*R^3 +
    (p.edge b : ℝ)*R^4 =
      p.c₀*D^4 + p.c₁*Y*D^3 + p.c₂*Y^2*D^2 + p.c₃*Y^3*D + p.c₄*Y^4 := by
  dsimp [edge, side, middle]
  push_cast
  ring

private theorem leaf_pos (p : Quartic) (a b : ℤ) (x : ℝ)
    (hab : a < b) (h₀ : 0 < p.edge a) (h₁ : 0 < p.side a b)
    (h₂ : 0 < p.middle a b) (h₃ : 0 < p.side b a) (h₄ : 0 < p.edge b)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) : 0 < p.eval x := by
  have h : (a : ℝ) < b := by exact_mod_cast hab
  have H₀ : 0 < (p.edge a : ℝ) := by exact_mod_cast h₀
  have H₁ : 0 < (p.side a b : ℝ) := by exact_mod_cast h₁
  have H₂ : 0 < (p.middle a b : ℝ) := by exact_mod_cast h₂
  have H₃ : 0 < (p.side b a : ℝ) := by exact_mod_cast h₃
  have H₄ : 0 < (p.edge b : ℝ) := by exact_mod_cast h₄
  have hL : 0 ≤ (b : ℝ) - x := sub_nonneg.mpr hb
  have hR : 0 ≤ x - (a : ℝ) := sub_nonneg.mpr ha
  have hp : 0 < p.eval x * ((b : ℝ) - a)^4 := by
    have id := bernstein p a b (b-x) (x-a)
    dsimp only at id
    rw [show (b : ℝ)-x+(x-a) = b-a by ring,
        show (a : ℝ)*(b-x)+b*(x-a) = x*(b-a) by ring] at id
    calc
      0 < (p.edge a : ℝ)*(b-x)^4 + (p.side a b : ℝ)*(b-x)^3*(x-a) +
        (p.middle a b : ℝ)*(b-x)^2*(x-a)^2 + (p.side b a : ℝ)*(b-x)*(x-a)^3 +
        (p.edge b : ℝ)*(x-a)^4 := by
          rcases lt_or_eq_of_le hb with hlt | heq
          · have : 0 < (b : ℝ) - x := sub_pos.mpr hlt
            positivity
          · have : 0 < x - (a : ℝ) := sub_pos.mpr (heq.symm ▸ h)
            positivity
      _ = p.eval x * ((b : ℝ) - a)^4 := by rw [id]; unfold eval; ring
  exact pos_of_mul_pos_left hp (by positivity)

theorem verify_sound (p : Quartic) {a b : ℤ}
    (ok : p.verify a b = true) (x : ℝ)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) : 0 < p.eval x := by
  refine check_sound (β := ℝ) le_total (val := fun z : ℤ => (z : ℝ))
    (goal := fun y => 0 < p.eval (y ())) (test := p.test)
    (cut := midpoint) (depth := 3) (b := ⟨fun _ => a, fun _ => b⟩)
    ?_ ok (fun _ => x) (fun _ => ⟨ha, hb⟩)
  intro box h y hy
  simp only [test, decide_eq_true_eq] at h
  obtain ⟨hab, h₀, h₁, h₂, h₃, h₄⟩ := h
  exact leaf_pos p _ _ _ hab h₀ h₁ h₂ h₃ h₄ (hy ()).1 (hy ()).2

end Quartic

private theorem cubic_pos {z A s : ℤ} (ok : (cubic z A s).verify 0 z = true)
    (x : ℝ) (hx : 0 ≤ x) (hz : x ≤ (z : ℝ)/1000) :
    0 < (z : ℝ)/1000*(1-s*x) +
        x*(97/100*(s*x) + 1/5*x^2 - (A : ℝ)/1000) := by
  have hp := Quartic.verify_sound _ ok (1000*x)
    (by push_cast; linarith) (by linarith)
  have hid : (cubic z A s).eval (1000*x) =
      5000000000 * ((z : ℝ)/1000*(1-s*x) +
        x*(97/100*(s*x) + 1/5*x^2 - (A : ℝ)/1000)) := by
    dsimp [cubic, Quartic.eval]
    push_cast
    ring
  rw [hid] at hp
  linarith only [hp]

private theorem quartic_pos {z A : ℤ}
    (ok : (quartic z A).verify |1000-z| (1000+z) = true)
    (u : ℝ) (hu : |1-(z : ℝ)/1000| ≤ u) (hv : u ≤ 1+(z : ℝ)/1000) :
    let h := (1 + ((z : ℝ)/1000)^2 - u^2)/2
    0 < u + 97/100*h + 1/5*(2*h^2 - ((z : ℝ)/1000)^2) - (A : ℝ)/1000 := by
  have hp := Quartic.verify_sound _ ok (1000*u)
    (by push_cast; rw [abs_le]; rcases abs_le.mp hu with ⟨h₁,h₂⟩; constructor <;> linarith)
    (by push_cast; linarith)
  let h := (1 + ((z : ℝ)/1000)^2 - u^2)/2
  have hid : (quartic z A).eval (1000*u) = 10000000000000 *
      (u + 97/100*h + 1/5*(2*h^2 - ((z : ℝ)/1000)^2) - (A : ℝ)/1000) := by
    dsimp [quartic, Quartic.eval, h]
    push_cast
    ring
  rw [hid] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

/-- All 12 univariate inequalities used in the endpoint reduction in
    “Two reciprocal moments”. This is a statement for every real argument
    in the closed intervals, including all endpoints and cuts. -/
theorem reciprocal_endpoints {z A : ℤ} (row : Row z A) :
    let Z₀ := (z : ℝ)/1000
    let A₀ := (A : ℝ)/1000
    (∀ h : ℝ, |h| ≤ Z₀ →
      0 < Z₀*(1-h) + |h| *(97/100*h + 1/5*h^2 - A₀)) ∧
    (∀ Z : ℝ, Z = Z₀ ∨ Z = 3/2 → ∀ u : ℝ, |1-Z| ≤ u → u ≤ 1+Z →
      let h := (1 + Z^2 - u^2)/2
      0 < u + 97/100*h + 1/5*(2*h^2 - Z^2) - A₀) := by
  have ok := rows_verified row
  simp only [checkRow, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨neg, pos⟩, small⟩, large⟩ := ok
  dsimp only
  constructor
  · intro h hh
    rcases le_total h 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hh ⊢
      have hp := cubic_pos neg (-h) (neg_nonneg.mpr hneg) hh
      push_cast at hp
      simpa only [neg_mul, one_mul, neg_neg, neg_sq] using hp
    · rw [abs_of_nonneg hpos] at hh ⊢
      have hp := cubic_pos pos h hpos hh
      push_cast at hp
      simpa only [one_mul] using hp
  · intro Z hZ u hu hv
    rcases hZ with rfl | rfl
    · have hz : 0 ≤ 1000-z := by
        rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact quartic_pos (z := z) (A := A) (by rw [abs_of_nonneg hz]; exact small) u hu hv
    · rw [show (3:ℝ)/2 = ((1500 : ℤ) : ℝ)/1000 by norm_num] at hu hv ⊢
      exact quartic_pos (z := 1500) (A := A) (by norm_num; exact large) u hu hv

end Borcea.BoxCheck

namespace Borcea.BoxCheck

/-! ### From the endpoints to arbitrary complex arguments

Write h = Z Re W and q = Z² ‖W‖². The desired right side is affine in q.
At q = h² and q = Z² it can be handled by the polynomials above.
-/

private noncomputable def rhs (A h q : ℝ) : ℝ :=
  A - 97/100*h - 1/5*(2*h^2-q)

private theorem row_bounds {z A : ℤ} (row : Row z A) :
    let Z₀ := (z : ℝ)/1000
    3/4 ≤ Z₀ ∧ Z₀ ≤ 1 ∧ (A : ℝ)/1000 < 1 - 3/100*Z₀ + 1/5*Z₀^2 := by
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

private theorem real_large {z A : ℤ} (row : Row z A) {h : ℝ}
    (large : (z : ℝ)/1000 ≤ |h|) : rhs ((A : ℝ)/1000) h (h^2) < |1-h| := by
  obtain ⟨hz, _, hA⟩ := row_bounds row
  have p := mul_nonneg (sub_nonneg.mpr large)
    (show 0 ≤ 1/5*(|h|+(z : ℝ)/1000) - 3/100 by linarith [abs_nonneg h])
  unfold rhs
  linarith only [hA, p, sq_abs h, le_abs_self h, le_abs_self (1-h)]

private theorem lower_edge {z A : ℤ} (row : Row z A) {h Z : ℝ}
    (hZ : (z : ℝ)/1000 ≤ Z) (hh : 0 < h) (hhZ : |h| ≤ Z) :
    rhs ((A : ℝ)/1000) h (h^2) < Z*|1-h| / h := by
  apply (lt_div_iff₀ hh).mpr
  rcases le_total |h| ((z : ℝ)/1000) with small | large
  · have f := (reciprocal_endpoints row).1 h small
    rw [abs_of_pos hh] at f
    have hz := (row_bounds row).1
    have m : ((z : ℝ)/1000)*(1-h) ≤ Z*|1-h| :=
      (mul_le_mul_of_nonneg_left (le_abs_self (1-h)) (by linarith)).trans
        (mul_le_mul_of_nonneg_right hZ (abs_nonneg _))
    unfold rhs
    linarith only [f, m]
  · have m := mul_lt_mul_of_pos_right (real_large row large) hh
    refine m.trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self h).trans hhZ) (abs_nonneg _)

/-- On the upper edge an increase in u² costs only one fifth as much
    on the right. Both u and v are at most 5/2. -/
private theorem raise_top {A h a b u v : ℝ} (hab : a ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ 5/2)
    (hu2 : u^2 = 1+b-2*h) (hv2 : v^2 = 1+a-2*h)
    (hv : rhs A h a < v) : rhs A h b < u := by
  have hle : v ≤ u := le_of_sq_le_sq (by linarith) hu
  have hp := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 5-u-v by linarith)
  unfold rhs at hv ⊢
  linarith only [hp, hu2, hv2, hv]

private theorem upper_edge {z A : ℤ} (row : Row z A) {h Z u : ℝ}
    (hZ : (z : ℝ)/1000 ≤ Z) (hB : Z ≤ 3/2) (hh : |h| ≤ Z)
    (hu : 0 ≤ u) (hu2 : u^2 = 1 + Z^2 - 2*h) :
    rhs ((A : ℝ)/1000) h (Z^2) < u := by
  let Z₀ := (z : ℝ)/1000
  obtain ⟨hz, hz', _⟩ := row_bounds row
  have hz0 : 0 ≤ Z₀ := by dsimp [Z₀]; linarith
  have hz1 : Z₀ ≤ 1 := hz'
  have hZ0 : 0 ≤ Z := hz0.trans hZ
  have hu' : u ≤ 5/2 := by
    have hi : u ≤ 1+Z := le_of_sq_le_sq (by linarith [(abs_le.mp hh).1]) (by linarith)
    linarith
  rcases le_total |h| Z₀ with small | large
  · let v := Real.sqrt (1+Z₀^2-2*h)
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have vlo : (1-Z₀)^2 ≤ 1+Z₀^2-2*h := by linarith [(abs_le.mp small).2]
    have hv2 : v^2 = 1+Z₀^2-2*h := Real.sq_sqrt ((sq_nonneg _).trans vlo)
    have vl : |1-Z₀| ≤ v := le_of_sq_le_sq (by rw [sq_abs, hv2]; exact vlo) hv
    have vr : v ≤ 1+Z₀ :=
      le_of_sq_le_sq (by linarith [(abs_le.mp small).1]) (by linarith)
    have f := (reciprocal_endpoints row).2 Z₀ (Or.inl rfl) v vl vr
    dsimp only at f
    rw [show (1+Z₀^2-v^2)/2 = h by linarith] at f
    apply raise_top ((sq_le_sq₀ hz0 hZ0).mpr hZ) hu hu' hu2 hv2
    unfold rhs
    linarith only [f]
  · have hh2 : h^2 ≤ Z^2 := by
      rw [← sq_abs h]
      exact (sq_le_sq₀ (abs_nonneg _) hZ0).mpr hh
    exact raise_top hh2 hu hu' hu2 (by rw [sq_abs]; ring) (real_large row large)

/-- A chord bound with no division. At T, q and Q, the value times
    the square of the corresponding ordinate is affine in the abscissa.
    In the increasing case the ordinates lie above their chord. -/
private theorem chord {T q Q v d u J : ℝ}
    (hq : 0 < q) (htq : T ≤ q) (hqQ : q < Q)
    (hd : 0 ≤ d) (hvu : v^2 ≤ u^2)
    (htv : T*v^2 = Q*(T+J)) (hqd : q*d^2 = Q*(q+J)) (hu : u^2 = Q+J) :
    (Q-q)*v + (q-T)*u ≤ (Q-T)*d := by
  have lt : T < Q := htq.trans_lt hqQ
  have id : q * (((Q-T)*d)^2 - ((Q-q)*v+(q-T)*u)^2)
      = (Q-q)*(q-T)*((Q-T)*(u^2-v^2)+q*(v-u)^2) := by
    linear_combination (Q-T)^2 * hqd - (Q-T)*(Q-q) * htv - (Q-T)*(q-T)*Q * hu
  have h1 := sub_pos.mpr hqQ
  have h2 := sub_nonneg.mpr htq
  have h3 := sub_pos.mpr lt
  have h4 := sub_nonneg.mpr hvu
  have h5 : 0 ≤ q * (((Q-T)*d)^2 - ((Q-q)*v+(q-T)*u)^2) := by
    rw [id]
    positivity
  exact le_of_sq_le_sq (sub_nonneg.mp (nonneg_of_mul_nonneg_right h5 hq))
    (mul_nonneg h3.le hd)

/-- The scalar form, with d the ratio of moduli on the left. -/
private theorem scalar_dual {z A : ℤ} (row : Row z A) {h Z q d : ℝ}
    (hZ : (z : ℝ)/1000 ≤ Z) (hB : Z ≤ 3/2)
    (hq : 0 < q) (hl : h^2 ≤ q) (hr : q ≤ Z^2)
    (hd : 0 ≤ d) (hqd : q*d^2 = Z^2*(q+(1-2*h))) :
    rhs ((A : ℝ)/1000) h q < d := by
  have hz := (row_bounds row).1
  have hZ0 : 0 ≤ Z := by linarith
  have hh : |h| ≤ Z := le_of_sq_le_sq (by rw [sq_abs]; exact hl.trans hr) hZ0
  let u := Real.sqrt (1+Z^2-2*h)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = 1+Z^2-2*h := Real.sq_sqrt (by linarith [sq_nonneg (1-h)])
  have hU := upper_edge row hZ hB hh hu hu2
  rcases le_or_gt u d with hud | hdu
  · unfold rhs at hU ⊢
    linarith only [hr, hU, hud]
  have hdu2 := (sq_lt_sq₀ hd hu).mpr hdu
  have hsign : 0 < (Z^2-q)*(2*h-1) := by
    have hdiff := mul_lt_mul_of_pos_left hdu2 hq
    rw [hu2, hqd] at hdiff
    linarith only [hdiff]
  have hqZ : q < Z^2 := hr.lt_of_ne (by
    intro e
    rw [e, sub_self, zero_mul] at hsign
    exact lt_irrefl _ hsign)
  have hhalf : 0 < 2*h-1 := pos_of_mul_pos_right hsign (sub_nonneg.mpr hr)
  have hpos : 0 < h := by linarith
  let v := Z*|1-h| / h
  have hv2 : h^2*v^2 = Z^2*(h^2+(1-2*h)) := by
    dsimp only [v]
    rw [div_pow, mul_pow, sq_abs]
    field_simp
    ring
  have hvu : v^2 ≤ u^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
    rw [hv2, hu2]
    linarith only [mul_nonneg (sub_nonneg.mpr (hl.trans hr)) hhalf.le]
  have hlow := lower_edge row hZ hpos hh
  have hch := chord hq hl hqZ hd hvu hv2 hqd (by linarith only [hu2])
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hl.trans hr))
  refine lt_of_lt_of_le ?_ hch
  change rhs _ _ _ < v at hlow
  have a := mul_lt_mul_of_pos_left hlow (sub_pos.mpr hqZ)
  have b := mul_le_mul_of_nonneg_left hU.le (sub_nonneg.mpr hl)
  unfold rhs at a b ⊢
  linarith only [a, b]

/-- The reciprocal moment inequality, strict for the three tabulated
    pairs (z,A) = (1000 Z₀, 1000 A₀). No numerical oracle is needed. -/
theorem reciprocal_dual {z A : ℤ} (row : Row z A) {W : ℂ} {Z : ℝ}
    (hW : 0 < ‖W‖) (hW' : ‖W‖ ≤ 1) (hZ : (z : ℝ)/1000 ≤ Z) (hB : Z ≤ 3/2) :
    (A : ℝ)/1000 - 97/100*Z*W.re - 1/5*Z^2*(W^2).re <
      ‖1 - (Z : ℂ)*W‖ / ‖W‖ := by
  have hZ0 : 0 < Z := by linarith [(row_bounds row).1]
  have hq : 0 < Z^2 * ‖W‖^2 := by positivity
  have hl : (Z * W.re)^2 ≤ Z^2 * ‖W‖^2 := by
    rw [mul_pow, ← sq_abs W.re]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (abs_nonneg _) hW.le).mpr (Complex.abs_re_le_norm W)) (sq_nonneg Z)
  have hr : Z^2 * ‖W‖^2 ≤ Z^2 := by
    have m := (sq_le_sq₀ hW.le (show (0 : ℝ) ≤ 1 by norm_num)).mpr hW'
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using m)
  have hs : ‖1 - (Z : ℂ)*W‖^2 = Z^2 * ‖W‖^2 + (1-2*(Z*W.re)) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hid : (Z^2 * ‖W‖^2) * (‖1 - (Z : ℂ)*W‖ / ‖W‖)^2 =
      Z^2 * (Z^2 * ‖W‖^2 + (1-2*(Z*W.re))) := by
    rw [div_pow, hs]
    field_simp
  have hv := scalar_dual row hZ hB hq hl hr (by positivity) hid
  have hre : 2*(Z*W.re)^2 - Z^2 * ‖W‖^2 = Z^2*(W^2).re := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two W, Complex.mul_re]
    ring
  unfold rhs at hv
  rw [hre] at hv
  linarith only [hv]

end Borcea.BoxCheck

namespace Borcea.BoxCheck

/-- Average the pointwise inequality over any nonempty finite list. -/
theorem reciprocal_average {z A : ℤ} (row : Row z A)
    {n : ℕ} (hn : 0 < n) {W : Fin n → ℂ} {Z : ℝ}
    (hW : ∀ i, 0 < ‖W i‖) (hW' : ∀ i, ‖W i‖ ≤ 1)
    (hZ : (z : ℝ)/1000 ≤ Z) (hB : Z ≤ 3/2) :
    (n : ℝ)*((A : ℝ)/1000) - 97/100*Z*‖∑ i, W i‖ -
      1/5*Z^2*‖∑ i, (W i)^2‖ < ∑ i, ‖1 - (Z : ℂ)*W i‖ / ‖W i‖ := by
  have hZ0 : 0 < Z := by linarith [(row_bounds row).1]
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := Finset.sum_lt_sum_of_nonempty ne
    (fun i _ => reciprocal_dual row (hW i) (hW' i) hZ hB)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum] at h
  exact lt_of_le_of_lt (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))) h

private theorem root_term {X l t : ℂ} (Z : ℝ)
    (ht : 0 < ‖t‖) (hX : ‖t‖ ≤ ‖X-l‖) :
    ‖1-(Z : ℂ)*(t/(X-l))‖ / ‖t/(X-l)‖ = ‖X-(l+(Z : ℂ)*t)‖ / ‖t‖ := by
  have hx := ht.trans_le hX
  have hne := norm_pos_iff.mp hx
  have hid : 1-(Z : ℂ)*(t/(X-l)) = (X-(l+(Z : ℂ)*t))/(X-l) := by
    field_simp
    ring
  rw [hid, norm_div, norm_div]
  field_simp

/-- Original-root version. Write t = p₀ e and take D = 1+L.
    The two hypotheses on the sums are the unscaled reciprocal moments.
    Repeated entries of X are allowed. -/
theorem original_roots {z A : ℤ} (row : Row z A)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℂ} {l t : ℂ} {Z D H₁ H₂ : ℝ}
    (ht : 0 < ‖t‖) (hX : ∀ i, ‖t‖ ≤ ‖X i-l‖)
    (hZ : (z : ℝ)/1000 ≤ Z) (hB : Z ≤ 3/2) (hD : Z*‖t‖ ≤ D)
    (h₁ : ‖∑ i, (X i-l)⁻¹‖ ≤ (n : ℝ)*H₁)
    (h₂ : ‖∑ i, ((X i-l)⁻¹)^2‖ ≤ (n : ℝ)*H₂) :
    (n : ℝ)*((A : ℝ)/1000 - 97/100*D*H₁ - 1/5*D^2*H₂) <
      (∑ i, ‖X i-(l+(Z : ℂ)*t)‖) / ‖t‖ := by
  have hZ0 : 0 < Z := by linarith [(row_bounds row).1]
  let W (i : Fin n) := t/(X i-l)
  have hW (i : Fin n) : 0 < ‖W i‖ := by
    unfold W
    rw [norm_div]
    exact div_pos ht (ht.trans_le (hX i))
  have hW' (i : Fin n) : ‖W i‖ ≤ 1 := by
    unfold W
    rw [norm_div]
    exact (div_le_one (ht.trans_le (hX i))).mpr (hX i)
  have avg := reciprocal_average row hn hW hW' hZ hB
  have eq : ∑ i, ‖1 - (Z : ℂ)*W i‖ / ‖W i‖ =
      (∑ i, ‖X i-(l+(Z : ℂ)*t)‖) / ‖t‖ := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (root_term Z ht (hX i)).trans (div_eq_mul_inv _ _)
  rw [eq] at avg
  have h₁' : Z * ‖∑ i, W i‖ ≤ D * ((n : ℝ)*H₁) := by
    have sum : ∑ i, W i = t * ∑ i, (X i-l)⁻¹ := by
      simp only [W, div_eq_mul_inv, Finset.mul_sum]
    rw [sum, norm_mul, ← mul_assoc]
    exact mul_le_mul hD h₁ (norm_nonneg _) ((mul_pos hZ0 ht).le.trans hD)
  have h₂' : Z^2 * ‖∑ i, (W i)^2‖ ≤ D^2 * ((n : ℝ)*H₂) := by
    have sum : ∑ i, (W i)^2 = t^2 * ∑ i, ((X i-l)⁻¹)^2 := by
      simp only [W, div_eq_mul_inv, Finset.mul_sum, mul_pow]
    rw [sum, norm_mul, norm_pow, ← mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (mul_pos hZ0 ht).le hD 2)
      h₂ (norm_nonneg _) (sq_nonneg _)
  linarith only [avg, h₁', h₂']


/-- Sufficient thresholds for the three degree ranges, rounded outwards
    for use with the moment estimates. Here D is a bound on Z ‖t‖. -/
inductive Thresholds : ℤ → ℤ → ℝ → ℝ → ℝ → ℝ → Prop
  | first : Thresholds 760 1092 (93/100) (115/100) (17/10000) (525/10000)
  | second : Thresholds 810 1104 (91/100) (119/100) (1/10000) (4/1000)
  | third : Thresholds 880 1120 (894/1000) (119/100) (1/100000) (2/10000)

private theorem threshold_gap {z A : ℤ} {K D H₁ H₂ : ℝ}
    (bounds : Thresholds z A K D H₁ H₂) :
    Row z A ∧ 0 < K ∧ D ≤ 3/2 * (K * (9/10)) ∧
    1 < K * ((A : ℝ)/1000 - 97/100*D*H₁ - 1/5*D^2*H₂) := by
  cases bounds <;> norm_num [Row]

/-- Center exclusion for each of the three rows. The moment hypotheses
    and the radius bound are explicit. The scalar gap is checked in Lean. -/
theorem exclude_center {z A : ℤ} {K D H₁ H₂ : ℝ}
    (bounds : Thresholds z A K D H₁ H₂)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℂ} {l t : ℂ} {Z R : ℝ}
    (hR : 9/10 ≤ R) (ht : ‖t‖ = K*R) (hX : ∀ i, ‖t‖ ≤ ‖X i-l‖)
    (hZ : (z : ℝ)/1000 ≤ Z) (hD : Z*‖t‖ ≤ D)
    (h₁ : ‖∑ i, (X i-l)⁻¹‖ ≤ (n : ℝ)*H₁)
    (h₂ : ‖∑ i, ((X i-l)⁻¹)^2‖ ≤ (n : ℝ)*H₂) :
    (n : ℝ)*R < ∑ i, ‖X i-(l+(Z : ℂ)*t)‖ := by
  obtain ⟨row, hk, hu, hg⟩ := threshold_gap bounds
  have hr : 0 < R := by linarith
  have hp : 0 < ‖t‖ := ht.symm ▸ mul_pos hk hr
  have hB : Z ≤ 3/2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [ht, hD, hu, mul_le_mul_of_nonneg_left hR hk.le]
  have ha := (lt_div_iff₀ hp).mp (original_roots row hn hp hX hZ hB hD h₁ h₂)
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  refine lt_trans ?_ ha
  rw [ht]
  linarith only [mul_lt_mul_of_pos_right hg (mul_pos h hr)]

end Borcea.BoxCheck
