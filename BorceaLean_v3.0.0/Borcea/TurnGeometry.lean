import Borcea.TurnQuad
import Borcea.SevenRegion
import Borcea.CentralKernelRound

/-! The line is chosen on the side determined by the sign of the
imaginary part of the reciprocal mean. The endpoint is the orthogonal
projection of the distinguished root onto the perpendicular line. -/
namespace Borcea.Seven.Turn.Dir
open Central
noncomputable section

def line (v : Dir) (z : ℂ) : ℂ :=
  ⟨v.cos,if 0 ≤ z.im then -v.sin else v.sin⟩

def axis (v : Dir) (z : ℂ) : ℂ :=
  ⟨v.sin,if 0 ≤ z.im then v.cos else -v.cos⟩

variable {v : Dir} {m : ℕ} {r : Residual m} {d : Region}

theorem line_unit (hv : v.Good) (z : ℂ) : ‖v.line z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp [line]
  split <;> nlinarith [trig hv]

theorem axis_unit (hv : v.Good) (z : ℂ) : ‖v.axis z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp [axis]
  split <;> nlinarith [trig hv]

theorem axis_im (v : Dir) (z : ℂ) : |(v.axis z).im| = v.cos := by
  dsimp [axis]
  split <;> simp [abs_of_nonneg v.cos_nonneg]

theorem axis_mul (v : Dir) (z : ℂ) : z.im*(v.axis z).im = |z.im| * v.cos := by
  dsimp [axis]
  split
  next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (not_le.mp h)]; ring

theorem projection (hv : v.Good) (z : ℂ) (a : ℝ) :
    (a:ℂ) - ((a*v.cos:ℝ):ℂ)*v.line z =
      ((a*(v.axis z).re:ℝ):ℂ)*v.axis z := by
  apply Complex.ext <;> simp only [line,axis, Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  · linear_combination -a*trig hv
  · split <;> ring

theorem low_bound (v : Dir) (hd : d.Fits r) :
    v.low d ≤ (v.line (primitiveMean r.a r.w)*primitiveMean r.a r.w).re := by
  have he (z : ℂ) : (v.line z*z).re = v.cos*z.re + v.sin*|z.im| := by
    rw [Complex.mul_re]
    dsimp [line]
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (not_le.mp h)]; ring
  rw [he,low]
  exact add_le_add (mul_le_mul_of_nonneg_left hd.l v.cos_nonneg)
    (mul_le_mul_of_nonneg_left hd.i v.sin_nonneg)

theorem norm_bound (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    ‖primitiveMean r.a r.w‖ ≤ rd (normCap d) := by
  change _ ≤ val (min 9000000000 (hyp d.r d.j))
  rw [Box.vmin]
  refine le_min ?_ (Box.hyp_norm ?_ hd.j)
  · norm_num [val] at hn ⊢
    exact hn
  · rw [abs_of_nonneg ((rd_nonneg _).trans hd.l)]
    exact hd.re

end
end Borcea.Seven.Turn.Dir
