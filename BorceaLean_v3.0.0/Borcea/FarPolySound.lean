import Borcea.FarPolyData

/-! Evaluation of the cleared denominator calculation in Section 4. -/
namespace Borcea.Far.Check
noncomputable section

def pe (a y b : ℝ) : Poly → ℝ := val (val (eval (b^2)) y) a
def ce (a y b : ℝ) (p : Pair) : ℂ :=
  (pe a y b p.1:ℂ) + (b:ℂ)*Complex.I*(pe a y b p.2:ℂ)

theorem pe_sound (a y b : ℝ) : Sound (pe a y b) :=
  ((castSound.val_sound _).val_sound _).val_sound _

variable (a y b : ℝ)

theorem pe_add (p q : Poly) : pe a y b (add p q) = pe a y b p + pe a y b q :=
  (pe_sound a y b).plus_eq _ _

theorem pe_mul (p q : Poly) : pe a y b (mul p q) = pe a y b p * pe a y b q :=
  (pe_sound a y b).times_eq _ _

theorem pe_lit (i : ℤ) : pe a y b (lit i) = i := (pe_sound a y b).lit_eq _

theorem pe_a : pe a y b realPart = a := by simp [pe,realPart,eval,val]
theorem pe_y : pe a y b excess = y := by simp [pe,excess,eval,val]
theorem pe_t : pe a y b imagSq = b^2 := by simp [pe,imagSq,eval,val]

theorem ce_add (p q : Pair) : ce a y b (pairAdd p q) = ce a y b p + ce a y b q := by
  simp only [ce,pairAdd,pe_add,Complex.ofReal_add]
  ring

theorem ce_scaled (c : Poly) (p : Pair) :
    ce a y b (scaled c p) = (pe a y b c:ℂ) * ce a y b p := by
  simp only [ce,scaled,pe_mul,Complex.ofReal_mul]
  ring

theorem ce_step (s : ℤ) (c : Poly) (p : Pair) :
    ce a y b (step s c p) =
      (pe a y b c:ℂ) * ((a:ℂ)+(b:ℂ)*Complex.I+s) * ce a y b p := by
  rw [step, ce_scaled]
  simp only [ce,pe_mul,pe_lit,pe_add,pe_a,pe_t]
  push_cast
  linear_combination -((pe a y b c:ℂ)*(b:ℂ)^2*(pe a y b p.2:ℂ)) * Complex.I_sq

theorem ce_sq (p : Pair) : pe a y b (sq p) = ‖ce a y b p‖^2 := by
  simp only [sq,pe_add,pe_mul,pe_t,ce,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem pe_nonnegative {k : ℕ} (h : verified k = true) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0 ≤ pe a y b (diff k) := by
  simp only [verified,List.all_eq_true] at h
  exact val_nonneg ha fun i hi => val_nonneg hy fun j hj =>
    check_sound (h i hi j hj) (sq_nonneg _)

theorem ce_bound {k : ℕ} (h : verified k = true) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    27/100 * ‖ce a y b (run k k).2.1‖ ≤ ‖ce a y b (run k k).1‖ := by
  have ht := pe_nonnegative a y b h ha hy
  simp only [diff,pe_add,pe_mul,pe_lit,ce_sq] at ht
  norm_num at ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [ht]

theorem pe_D (k j : ℕ) :
    pe a y b (D k j) = (den k:ℝ) * (82-(k:ℝ)+j+y) := by
  simp only [D,pe_mul,pe_add,pe_lit,pe_y]
  push_cast
  rfl

theorem pe_N (k j : ℕ) :
    pe a y b (N k j) = (num k:ℝ) * ((k:ℝ)-j) * (80+y) := by
  simp only [N,pe_mul,pe_add,pe_lit,pe_y]
  push_cast
  rfl
end
end Borcea.Far.Check
