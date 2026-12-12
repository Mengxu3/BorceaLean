import Borcea.ExteriorFastRootSound
import Borcea.ProjectionDisk
import Borcea.ProjectionApprox

/-!
# Rational node bounds for the projected integral

Given a certified enclosure of the logarithm, each expression here is an
executable lower bound on the real part after rotation. These bounds can
be combined by taking the largest available one.
-/
namespace Borcea.Projection

variable {w z : ℂ} {H A : ℝ} {l u p q R β M : ℚ} {K : ℕ}

def sqrtUpper (x : ℚ) : ℚ := ((Nat.sqrt ⌈x*10^24⌉₊).succ : ℚ) / 10^12

theorem sqrtUpper_nonneg (x : ℚ) : (0:ℝ) ≤ sqrtUpper x := by
  unfold sqrtUpper
  positivity

theorem sqrtUpper_sq (x : ℚ) : (x:ℝ) ≤ (sqrtUpper x:ℝ)^2 := by
  rw [← Rat.cast_pow]
  apply Rat.cast_le.mpr
  rw [sqrtUpper,div_pow,le_div_iff₀ (by positivity : (0:ℚ) < (10^12)^2),← pow_mul]
  have he : (12:ℕ)*2 = 24 := rfl
  rw [he]
  refine (Nat.le_ceil _).trans ?_
  let n : ℕ := ⌈x*10^(24:ℕ)⌉₊
  change (n:ℚ) ≤ ((Nat.sqrt n).succ:ℚ)^2
  exact_mod_cast (Nat.lt_succ_sqrt' n).le

def angleQ (β p q : ℚ) := max |β-p| |β-q|

theorem angleQ_cast (β p q : ℚ) : (angleQ β p q:ℝ) = angle β p q := by
  unfold angleQ angle
  push_cast
  rfl

def rectangleQ (β M l p q : ℚ) : ℚ :=
  let c := cosine (angleQ β p q)
  if 0 ≤ c then c*expLow l else c*M

theorem rectangleQ_le (he : Complex.exp w = z) (hM : ‖z‖ ≤ M)
    (hr : (l:ℝ) ≤ w.re ∧ (p:ℝ) ≤ -w.im ∧ -w.im ≤ (q:ℝ)) :
    (rectangleQ β M l p q : ℝ) ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  have hc := cosine_bound (angleQ β p q)
  rw [angleQ_cast] at hc
  rw [← Complex.ofReal_ratCast]
  apply rectangle he hM hr hc
  unfold rectangleQ
  dsimp only
  split
  next h =>
    have h' : (0:ℝ) ≤ cosine (angleQ β p q) := by exact_mod_cast h
    rw [if_pos h',Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left (expLow_le _) h'
  next h =>
    have h' : ¬ (0:ℝ) ≤ cosine (angleQ β p q) := by exact_mod_cast h
    rw [if_neg h',Rat.cast_mul]

/-- A kernel-computable implementation with the same rounding. -/
def sqrtUpperFast (x : ℚ) : ℚ :=
  ((Exterior.fastRoot ⌈x*10^24⌉₊).succ : ℚ) / 10^12

theorem sqrtUpperFast_eq (x : ℚ) : sqrtUpperFast x = sqrtUpper x := by
  rw [sqrtUpperFast,Exterior.fastRoot_eq,sqrtUpper]

def stripQ (β M l u p q R : ℚ) (K k : ℕ) : ℚ :=
  let T := sqrtUpperFast (1-((k:ℚ)/K)^2)
  let c := cosine (angleQ β p q + R*(((k:ℚ)+1)/K))
  if 0 ≤ c then c*expLow (l-R*(1+T)) else c*expCap (u-R*(1-T)) M

def diskQ (β M l u p q R : ℚ) (K : ℕ) : ℚ :=
  ((List.range K).map (stripQ β M l u p q R K)).foldr min 1

private theorem min_le_mem {x : ℚ} {s : List ℚ} (hx : x ∈ s) :
    s.foldr min 1 ≤ x := by
  induction s with
  | nil => simp at hx
  | cons y s ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem diskQ_le (he : Complex.exp w = z) (hM : ‖z‖ ≤ M)
    (hd : ‖w - ⟨H-(R:ℝ),-A⟩‖ ≤ (R:ℝ))
    (hl : (l:ℝ) ≤ H) (hu : H ≤ (u:ℝ)) (hp : (p:ℝ) ≤ A) (hq : A ≤ (q:ℝ)) (hK : 0 < K) :
    (diskQ β M l u p q R K : ℝ) ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  rw [← Complex.ofReal_ratCast]
  apply disk he hM hd hl hu hp hq hK
  intro k hk
  let x := 1-((k:ℚ)/K)^2
  let b := angleQ β p q + R*(((k:ℚ)+1)/K)
  refine ⟨sqrtUpper x,cosine b,sqrtUpper_nonneg _,?_,?_,?_⟩
  · have hs := sqrtUpper_sq x
    dsimp only [x] at hs
    push_cast at hs
    exact hs
  · have hc := cosine_bound b
    dsimp only [b] at hc
    push_cast at hc
    rw [angleQ_cast] at hc
    exact hc
  · have hv : diskQ β M l u p q R K ≤ stripQ β M l u p q R K k :=
      min_le_mem (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    refine (Rat.cast_le.mpr hv).trans ?_
    unfold stripQ
    rw [sqrtUpperFast_eq]
    change ((if 0 ≤ cosine b then cosine b*expLow (l-R*(1+sqrtUpper x))
      else cosine b*expCap (u-R*(1-sqrtUpper x)) M : ℚ) : ℝ) ≤ _
    by_cases hc : 0 ≤ cosine b
    · have h' : (0:ℝ) ≤ cosine b := by exact_mod_cast hc
      rw [if_pos hc,if_pos h',Rat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ h'
      have ht := expLow_le (l-R*(1+sqrtUpper x))
      push_cast at ht
      exact ht
    · have h' : ¬ (0:ℝ) ≤ cosine b := by exact_mod_cast hc
      rw [if_neg hc,if_neg h',Rat.cast_mul]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge h')
      have ht := le_expCap (u-R*(1-sqrtUpper x)) M
      push_cast at ht
      exact ht

end Borcea.Projection
