import Borcea.FarPolarSchur
import Borcea.FarPoly

/-!
# A univariate closed-interval test for |A| − S|B₁|

For real coefficients and |z| = 1, the three entries of the evaluation
are Re p(z), Re(z p(z)) and |p(z)|² as polynomials in Re z. A Horner
step follows from z² = 2 Re(z) z − 1. The final comparison uses two
polynomial inequalities to clear square roots without reversing signs.
-/
namespace Borcea.Far.Circle
open Check
abbrev P := List ℤ

def minus (p q : P) := add p (mul [-1] q)

/-- Real part, shifted real part and squared modulus. -/
def data : P → P × P × P
  | [] => ([],[],[])
  | a :: l =>
    let t := data l
    (add [a] t.2.1, minus (mul [0,1] (add [a] (mul [2] t.2.1))) t.1,
      add [a*a] (add (mul [2*a] t.2.1) t.2.2))

def alt : P → P
  | [] => []
  | a :: l => a :: (alt l).map (times (-1))

/-- On [0,1] use x = 1/(1+t) and also check x = 0. -/
def unit (d : ℕ) (p : P) : Bool :=
  decide (0 ≤ p.headD 0) && Check.check d (shift p.reverse)

def band (d : ℕ) (p : P) := unit d p && unit d (alt p)

def diff (p q : P) (n s l : ℤ) :=
  minus (minus (mul [n*n] (data p).2.2) (mul [s*s] (data q).2.2)) [l*l]

def cost (d : ℕ) (p q : P) (n s l : ℤ) :=
  let f := diff p q n s l
  band d f && band d (minus (mul f f) (mul [4*s*s*l*l] (data q).2.2))

noncomputable section

private theorem eval_add (x : ℝ) (p q : P) :
    eval x (add p q) = eval x p + eval x q := val_add castSound x p q

private theorem eval_mul (x : ℝ) (p q : P) :
    eval x (mul p q) = eval x p * eval x q := val_mul castSound x p q

private theorem eval_int (x : ℝ) (a : ℤ) : eval x [a] = a := by simp [eval,val]

private theorem eval_var (x : ℝ) : eval x [0,1] = x := by simp [eval,val]

private theorem eval_minus (x : ℝ) (p q : P) :
    eval x (minus p q) = eval x p - eval x q := by
  rw [minus,eval_add,eval_mul,eval_int]
  push_cast
  ring

private theorem eval_alt (x : ℝ) (p : P) :
    eval x (alt p) = eval (-x) p := by
  induction p with
  | nil => simp [alt,eval,val]
  | cons a p ih =>
    change (a:ℝ)+x*eval x ((alt p).map (times (-1))) = (a:ℝ)+(-x)*eval (-x) p
    unfold eval
    rw [val_times castSound x (-1) (alt p)]
    change (a:ℝ)+x*(((-1:ℤ):ℝ)*eval x (alt p)) = _
    rw [ih]
    push_cast
    ring

private theorem circle_step {z : ℂ} (hz : ‖z‖ = 1) (a : ℤ) (w : ℂ) :
    (a + z*w).re = a + (z*w).re ∧
    (z*(a + z*w)).re = z.re*(a+2*(z*w).re) - w.re ∧
    ‖(a:ℂ)+z*w‖^2 = (a:ℝ)*a + (2*a*(z*w).re + ‖w‖^2) := by
  have h : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im]
  exact ⟨trivial, by linear_combination -w.re*h, by linear_combination (w.re^2+w.im^2)*h⟩

theorem data_eval {z : ℂ} (hz : ‖z‖ = 1) (p : P) :
    eval z.re (data p).1 = ((Schur.poly p).eval z).re ∧
    eval z.re (data p).2.1 = (z*(Schur.poly p).eval z).re ∧
    eval z.re (data p).2.2 = ‖(Schur.poly p).eval z‖^2 := by
  induction p with
  | nil => simp [data,Schur.poly,eval,val]
  | cons a p ih =>
    simp only [data,eval_add,eval_minus,eval_mul,eval_int,eval_var,
      ih.1,ih.2.1,ih.2.2,Schur.eval_cons]
    push_cast
    obtain ⟨he,hf,hg⟩ := circle_step hz a ((Schur.poly p).eval z)
    exact ⟨he.symm,hf.symm,hg.symm⟩

theorem unit_sound {p : P} {d : ℕ} (hc : unit d p = true)
    {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 1) : 0 ≤ eval x p := by
  simp only [unit,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨h₀,hc⟩ := hc
  rcases h₁.eq_or_lt with rfl|ht
  · cases p <;> simp [eval,val] at h₀ ⊢
    exact h₀
  have h := check_sound hc (sub_nonneg.mpr (one_le_inv₀ ht |>.mpr h₂))
  rw [val_shift,add_sub_cancel] at h
  have hu := mul_nonneg (pow_nonneg h₁ p.length) h
  rw [rev p ht] at hu
  exact nonneg_of_mul_nonneg_right hu ht

theorem band_sound {p : P} {d : ℕ} (hc : band d p = true)
    {x : ℝ} (h : |x| ≤ 1) : 0 ≤ eval x p := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hc
  rcases le_total 0 x with ha|ha
  · exact unit_sound h₀ ha (le_trans (le_abs_self x) h)
  have ht := unit_sound h₁ (neg_nonneg.mpr ha) (le_trans (neg_le_abs x) h)
  simpa only [eval_alt,neg_neg] using ht

private theorem roots {a b c : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 ≤ a^2-b^2-c^2)
    (h₂ : 0 ≤ (a^2-b^2-c^2)^2 - 4*b^2*c^2) : c ≤ a-b := by
  have h : 2*b*c ≤ a^2-b^2-c^2 := le_of_sq_le_sq (by linarith) h₁
  rw [le_sub_iff_add_le]
  exact le_of_sq_le_sq (by linarith) ha

theorem cost_sound {p q : P} {n s l : ℤ} {d : ℕ} (hn : 0 ≤ n)
    (hc : cost d p q n s l = true) {z : ℂ} (hz : ‖z‖ = 1) :
    (l:ℝ) ≤ n*‖(Schur.poly p).eval z‖ - s*‖(Schur.poly q).eval z‖ := by
  simp only [cost,Bool.and_eq_true] at hc
  have hx := (Complex.abs_re_le_norm z).trans_eq hz
  have h₁ := band_sound hc.1 hx
  have h₂ := band_sound hc.2 hx
  simp only [diff,eval_minus,eval_mul,eval_int,(data_eval hz p).2.2,
    (data_eval hz q).2.2] at h₁ h₂
  push_cast at h₁ h₂
  exact roots (by positivity) (by linarith only [h₁]) (by linarith only [h₂])

end
end Borcea.Far.Circle
