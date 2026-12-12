import Borcea.FarPolarBoundary

/-!
# Integer Schur test for a polynomial on the closed unit disk

Entries are in ascending order. At each step the last coefficient
cancels exactly. We leave common factors in place. The comparison
principle for quotients suffices to prove preservation of nonvanishing.
-/

namespace Borcea.Far.Schur
open Polynomial
open scoped ComplexConjugate

def mix (a b : ℤ) (f g : List ℤ) := List.zipWith (fun x y => a*x-b*y) f g

def step (a b : ℤ) (p : List ℤ) :=
  mix a b p.dropLast p.reverse.dropLast

def run : ℕ → List ℤ → Bool
  | 0, [a] => decide (a ≠ 0)
  | 0, _ => false
  | _+1, [] => false
  | d+1, a::l =>
    let b := (a::l).getLast (List.cons_ne_nil _ _)
    decide (|b| < |a|) && run d (step a b (a::l))

def check (p : List ℤ) := run (p.length-1) p

noncomputable section

def poly : List ℤ → Polynomial ℂ
  | [] => 0
  | a :: l => C (a:ℂ) + X*poly l

theorem eval_cons (a : ℤ) (l : List ℤ) (z : ℂ) :
    (poly (a::l)).eval z = a + z*(poly l).eval z := by
  simp only [poly,eval_add,eval_mul,eval_C,eval_X]

theorem eval_append (l : List ℤ) (a : ℤ) (z : ℂ) :
    (poly (l ++ [a])).eval z = (poly l).eval z + z^l.length*a := by
  induction l with
  | nil => simp [poly]
  | cons x l ih =>
    rw [List.cons_append,eval_cons,ih,eval_cons,List.length_cons,pow_succ]
    ring

theorem rev_eval (l : List ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    z*(poly l.reverse).eval z = z^l.length*conj ((poly l).eval z) := by
  have he : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  induction l with
  | nil => simp [poly]
  | cons x l ih =>
    rw [List.reverse_cons,eval_append,List.length_reverse, List.length_cons,eval_cons,
      map_add,map_mul,map_intCast,pow_succ]
    linear_combination ih - z^l.length * conj ((poly l).eval z) * he

theorem rev_norm (l : List ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(poly l.reverse).eval z‖ = ‖(poly l).eval z‖ := by
  have h := congrArg norm (rev_eval l hz)
  simpa only [norm_mul,norm_pow,hz,one_pow,one_mul,RCLike.norm_conj] using h

private theorem mix_eval (a b : ℤ) (l r : List ℤ) (he : l.length = r.length) (z : ℂ) :
    (poly (mix a b l r)).eval z =
      (a:ℂ)*(poly l).eval z - (b:ℂ)*(poly r).eval z := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp he.symm
    simp [hr,mix,poly]
  | cons x l ih =>
    cases r with
    | nil => simp at he
    | cons y r =>
      have hh : l.length = r.length := by simpa using he
      change (poly ((a*x-b*y)::mix a b l r)).eval z = _
      rw [eval_cons,ih r hh,eval_cons,eval_cons]
      push_cast
      ring

private theorem step_eval (a : ℤ) (l : List ℤ) (z : ℂ) :
    let p := a::l
    let b := p.getLast (List.cons_ne_nil _ _)
    (poly (step a b p)).eval z =
      (a:ℂ)*(poly p).eval z - (b:ℂ)*(poly p.reverse).eval z := by
  intro p b
  have hp : p.dropLast ++ [b] = p := List.dropLast_concat_getLast _
  have hr : p.reverse.dropLast ++ [a] = p.reverse := by
    simp [p]
  have hi : p.dropLast.length = p.reverse.dropLast.length := by simp
  have hm : mix a b p p.reverse = step a b p ++ [0] := by
    unfold step mix
    conv_lhs => lhs; rw [← hp]
    conv_lhs => rhs; rw [← hr]
    rw [List.zipWith_append hi]
    simp [List.zipWith,mul_comm a b]
  have he := mix_eval a b p p.reverse (by simp) z
  simpa only [hm,eval_append,Int.cast_zero,mul_zero,add_zero] using he

private theorem equal_moduli {x y : ℂ} (h : ‖x‖ = ‖y‖) (a b : ℤ) :
    ‖(a:ℂ)*y - (b:ℂ)*x‖ = ‖(a:ℂ)*x - (b:ℂ)*y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := congrArg (fun t : ℝ => t^2) h
  dsimp only at he
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im] at he ⊢
  linear_combination ((b:ℝ)^2-(a:ℝ)^2)*he


/-- Pull a strict Schur step back from the reduced polynomial. -/
private theorem step_sound (a : ℤ) (l : List ℤ)
    (hb : |(a::l).getLast (List.cons_ne_nil _ _)| < |a|)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 1 →
       (poly (step a ((a::l).getLast (List.cons_ne_nil _ _)) (a::l))).eval z ≠ 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : (poly (a::l)).eval z ≠ 0 := by
  let p := a::l
  let b := p.getLast (List.cons_ne_nil _ _)
  let g := poly (step a b p)
  let q := C (a:ℂ)*poly p.reverse - C (b:ℂ)*poly p
  have hq (w : ℂ) :
      q.eval w = (a:ℂ)*(poly p.reverse).eval w - (b:ℂ)*(poly p).eval w := by
    simp only [q,eval_sub,eval_mul,eval_C]
  have he (w : ℂ) :
      g.eval w = (a:ℂ)*(poly p).eval w - (b:ℂ)*(poly p.reverse).eval w := step_eval a l w
  have hn : ‖(b:ℂ)‖ < ‖(a:ℂ)‖ := by
    rw [Complex.norm_intCast, Complex.norm_intCast]
    exact_mod_cast hb
  have h₁ (w : ℂ) (hw : ‖w‖ ≤ 1) : (C (a:ℂ)*g).eval w ≠ 0 := by
    rw [eval_mul,eval_C]
    exact mul_ne_zero (norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)) (hg w hw)
  have h₂ (w : ℂ) (hw : ‖w‖ = 1) :
      ‖(C (b:ℂ)*q).eval w‖ < ‖(C (a:ℂ)*g).eval w‖ := by
    have hnorm : ‖q.eval w‖ = ‖g.eval w‖ := by
      rw [hq,he]
      exact equal_moduli (rev_norm p hw).symm a b
    simp only [eval_mul,eval_C,norm_mul,hnorm]
    exact mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr (hg w hw.le))
  have hl := compare_disk h₁ h₂ z hz
  intro hbad
  change (poly p).eval z = 0 at hbad
  simp only [eval_mul,eval_C,hq,he,hbad,mul_zero,sub_zero,zero_sub,
    norm_mul,norm_neg] at hl
  exact (lt_irrefl _) (by simpa only [mul_left_comm (‖(b:ℂ)‖) (‖(a:ℂ)‖)] using hl)

theorem run_sound {d : ℕ} {p : List ℤ} (hc : run d p = true) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → (poly p).eval z ≠ 0 := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simp [run] at hc
    | cons a l =>
      cases l with
      | nil =>
        simp only [run,decide_eq_true_eq] at hc
        intro z _
        simpa [poly] using (show (a:ℂ) ≠ 0 by exact_mod_cast hc)
      | cons b l => simp [run] at hc
  | succ d ih =>
    cases p with
    | nil => simp [run] at hc
    | cons a l =>
      simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact step_sound a l hc.1 (ih hc.2)

theorem check_sound {p : List ℤ} (hc : check p = true) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → (poly p).eval z ≠ 0 := run_sound hc

/-- Clearing denominators after scaling the variable to the unit disk. -/
theorem scaled_sound {p : List ℤ} {f : Polynomial ℂ} {R : ℝ}
    (hr : 0 < R) (hc : check p = true) {A : ℂ}
    (hp : ∀ z : ℂ, (poly p).eval z = A * f.eval ((R:ℂ)*z)) :
    ∀ z : ℂ, ‖z‖ ≤ R → f.eval z ≠ 0 := by
  intro z hz he
  have hh : ‖z/(R:ℂ)‖ ≤ 1 := by rw [norm_div,Complex.norm_of_nonneg hr.le,div_le_one hr]; exact hz
  apply check_sound hc _ hh
  rw [hp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),he,mul_zero]

example : check [3,1,-1] = true := by decide +kernel
example : check [1,1] = false := by decide +kernel
example : check [1,3,0] = false := by decide +kernel

end
end Borcea.Far.Schur
