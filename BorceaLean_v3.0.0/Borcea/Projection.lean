import Borcea.LogDisk

/-!
# Projection bounds from a logarithm

A lower cosine bound is useful on either side of zero. On the negative
side the appropriate modulus estimate is an upper bound. This also gives
a fallback at nodes with a vanishing product.
-/
namespace Borcea.Projection
noncomputable section

variable {z w : ℂ} {β v l u p q c b A M : ℝ}

/-- A single cosine bound on an entire symmetric interval. -/
def Cosine (b c : ℝ) := ∀ x : ℝ, |x| ≤ b → c ≤ Real.cos x

theorem Cosine.of_le_pi (hb : b ≤ Real.pi) (hc : c ≤ Real.cos b) : Cosine b c := by
  intro x hx
  rw [← Real.cos_abs x]
  exact hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hb hx)

theorem Cosine.of_le_neg_one (hc : c ≤ -1) : Cosine b c :=
  fun x _ => hc.trans (Real.neg_one_le_cos x)

theorem Cosine.mono {b' c' : ℝ} (h : Cosine b c) (hb : b' ≤ b) (hc : c' ≤ c) :
    Cosine b' c' := fun x hx => hc.trans (h x (hx.trans hb))

theorem fallback (β : ℝ) (hM : ‖z‖ ≤ M) :
    -M ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  apply (abs_le.mp (show |(Complex.exp ((β:ℂ)*Complex.I)*z).re| ≤ M from ?_)).1
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact hM

theorem from_log (he : Complex.exp w = z)
    (hl : l ≤ Real.exp w.re) (hu : Real.exp w.re ≤ u)
    (hc : c ≤ Real.cos (β+w.im)) (hv : v ≤ if 0 ≤ c then c*l else c*u) :
    v ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  rw [← he,← Complex.exp_add,Complex.exp_re]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re,neg_zero,zero_add]
  rw [mul_comm]
  refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
  split
  · exact mul_le_mul_of_nonneg_left hl ‹_›
  · exact mul_le_mul_of_nonpos_left hu (le_of_not_ge ‹_›)

/-- The angular error inside a rectangle uses only its two endpoints. -/
def angle (β p q : ℝ) : ℝ := max |β-p| |β-q|

theorem angle_le (hp : p ≤ A) (hq : A ≤ q) (β : ℝ) : |β-A| ≤ angle β p q := by
  apply abs_le.mpr
  constructor
  · have h := (abs_le.mp (show |β-q| ≤ angle β p q from le_max_right _ _)).1
    linarith
  · have h := (abs_le.mp (show |β-p| ≤ angle β p q from le_max_left _ _)).2
    linarith

theorem rectangle (he : Complex.exp w = z) (hM : ‖z‖ ≤ M)
    (hr : l ≤ w.re ∧ p ≤ -w.im ∧ -w.im ≤ q)
    (hc : Cosine (angle β p q) c)
    (hv : v ≤ if 0 ≤ c then c*Real.exp l else c*M) :
    v ≤ (Complex.exp ((β:ℂ)*Complex.I)*z).re := by
  rw [← he,Complex.norm_exp] at hM
  apply from_log he (Real.exp_le_exp.mpr hr.1) hM _ hv
  apply hc
  simpa only [sub_neg_eq_add] using angle_le hr.2.1 hr.2.2 β

end
end Borcea.Projection
