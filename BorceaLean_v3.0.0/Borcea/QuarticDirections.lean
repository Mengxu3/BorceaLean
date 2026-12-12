import Borcea.Core

/-! Projection onto the bisector of the two most widely separated rays.
Only the planar Gram determinant is used, so no angular subdivision or
trigonometric approximation is needed. -/
namespace Borcea.Small.Quartic
open scoped ComplexConjugate
noncomputable section

def dir (x : ℂ) : ℂ := x/(‖x‖:ℂ)

def dot (x y : ℂ) : ℝ := (x*conj y).re

theorem dir_norm {x : ℂ} (hx : 0 < ‖x‖) : ‖dir x‖ = 1 := by
  rw [dir,norm_div,Complex.norm_of_nonneg hx.le,div_self hx.ne']

theorem dir_mul {x : ℂ} (hx : 0 < ‖x‖) : (‖x‖:ℂ)*dir x = x :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')

theorem dot_symm (x y : ℂ) : dot x y = dot y x := by
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem dot_self {x : ℂ} (hx : ‖x‖ = 1) : dot x x = 1 := by
  rw [dot,mul_comm,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,hx,one_pow]

private theorem gram {X Y Z : ℂ} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    dot X Y^2 + dot Y Z^2 + dot X Z^2 - 2*dot X Y*dot Y Z*dot X Z = 1 := by
  let p := X*conj Y
  let q := Y*conj Z
  have he : p*q = X*conj Z := by
    rw [show p*q = X*(conj Y*Y)*conj Z by unfold p q;ring,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hy]
    simp
  have hp : p.re^2+p.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    simp [p,hx,hy]
  have hq : q.re^2+q.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    simp [q,hy,hz]
  change p.re^2+q.re^2+(X*conj Z).re^2-2*p.re*q.re*(X*conj Z).re = _
  rw [← he,Complex.mul_re p q]
  linear_combination q.im^2*hp + (1-p.re^2)*hq

private theorem middle {a b c : ℝ} (hl : -(1/2) < c)
    (ha : c ≤ a) (hb : c ≤ b) (hg : a^2+b^2+c^2-2*a*b*c = 1) :
    1+c ≤ a+b := by
  by_cases hc : 1 ≤ c
  · linarith
  have hp : 0 < a+b+1-c-2*c^2 := by
    linarith only [ha,hb,mul_pos (sub_pos.mpr (lt_of_not_ge hc))
      (show 0 < 1+2*c by linarith only [hl])]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hg,mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ 1+c by linarith only [hl])]

theorem projection {X Y Z : ℂ} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hl : -(1/2) < dot X Z) (ha : dot X Z ≤ dot X Y) (hb : dot X Z ≤ dot Y Z) :
    ∃ h L : ℝ, 0 ≤ h ∧ h ≤ L ∧ 2*(1-h^2) = 1-dot X Z ∧
      ∀ u v w : ℝ, h*(u+w)+L*v ≤ ‖(u:ℂ)*X+(v:ℂ)*Y+(w:ℂ)*Z‖ := by
  let d := ‖X+Z‖
  have he : d^2 = 2+2*dot X Z := by
    rw [show d^2 = Complex.normSq (X+Z) from Complex.sq_norm _,
      Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hx,hz]
    unfold dot
    ring
  have hd : 0 < d := by nlinarith only [he,hl,show 0 ≤ d from norm_nonneg _]
  have hm := middle hl ha hb (gram hx hy hz)
  refine ⟨d/2,(dot X Y+dot Y Z)/d,by positivity,?_,by linarith only [he],?_⟩
  · rw [le_div_iff₀ hd]
    linarith only [he,hm]
  intro u v w
  let b := (u:ℂ)*X+(v:ℂ)*Y+(w:ℂ)*Z
  have hk := Complex.re_le_norm (b*conj (X+Z))
  rw [norm_mul,RCLike.norm_conj] at hk
  have ht : dot b (X+Z) = u*(1+dot X Z)+v*(dot X Y+dot Y Z)+w*(dot X Z+1) := by
    simp only [b,dot,map_add,add_mul,mul_add,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]
    rw [show (X*conj X).re = 1 from dot_self hx,show (Z*conj Z).re = 1 from dot_self hz,
      show (Y*conj X).re = (X*conj Y).re from dot_symm _ _,
      show (Z*conj X).re = (X*conj Z).re from dot_symm _ _]
    ring
  apply le_of_mul_le_mul_right _ hd
  refine le_trans ?_ hk
  change _ ≤ dot b (X+Z)
  rw [ht,add_mul,mul_right_comm (_/d) v d,div_mul_cancel₀ _ hd.ne']
  linarith only [congrArg (fun x => x*u) he,congrArg (fun x => x*w) he]

end
end Borcea.Small.Quartic
