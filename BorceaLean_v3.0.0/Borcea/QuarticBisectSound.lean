import Borcea.BoxCheck
import Borcea.QuarticBisect

/-!
# Correctness of the quartic bisection

Clear the common power of the mesh denominator before doing any
comparison. For a fixed rectangle one choice of the multiplier
works for all its points, including all four edges.
-/

namespace Borcea.Small.QuarticBisect
noncomputable section

structure Possible (n x y h : ℝ) : Prop where
  pos : 0 < n
  fst : n ≤ 4*x
  snd : n ≤ 4*y
  cos0 : 0 ≤ h
  cos1 : h ≤ 47/50
  prod : 4*y*x^2 ≤ n^3
  pair : 4*y^2*n^2*(1-h^2) ≤ (4*y-n)^2*x^2
  combine : ∀ z : ℝ, n^4 ≤ z → 6*x^2*y^2 ≤ z → 6*x^4 ≤ z →
    40*n*h*(2*x*(z-6*x^2*y^2)+y*(z-6*x^4)) ≤ 57*n^2*z-17*n^6-640*y^2*x^4

namespace Possible

variable {n x y h a b c d : ℝ} (p : Possible n x y h)
include p

private theorem angle (hb : x ≤ b) (hd : y ≤ d) :
    4*d^2*n^2-b^2*(4*d-n)^2 ≤ (2*d*n*h)^2 := by
  have hn := p.pos
  have hy : 0 < y := by linarith only [p.snd,hn]
  have hx : 0 < x := by linarith only [p.fst,hn]
  have he : (4*y-n)*d ≤ (4*d-n)*y := by
    linarith only [mul_le_mul_of_nonneg_left hd hn.le]
  have hq : 0 ≤ 4*y-n := sub_nonneg.mpr p.snd
  have he' : (4*y-n)*d*x ≤ (4*d-n)*y*b :=
    mul_le_mul he hb hx.le ((mul_nonneg hq (hy.le.trans hd)).trans he)
  have ht := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hq (hy.le.trans hd)) hx.le) he' 2
  apply le_of_mul_le_mul_left _ (pow_pos hy 2)
  linarith only [ht, mul_le_mul_of_nonneg_left p.pair (sq_nonneg d)]

private theorem leaf {z : ℝ} (hz : n^4 ≤ z) (hp : 6*b^2*d^2 ≤ z) (hq : 6*b^4 ≤ z)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ x) (hb : x ≤ b) (hc' : c ≤ y) (hd : y ≤ d) :
    let A := 2*a*(z-6*b^2*d^2)+c*(z-6*b^4)
    let R := 57*n^2*z-17*n^6-640*c^2*a^4
    (40*A)^2*(4*d^2*n^2-b^2*(4*d-n)^2) ≤ (2*d*R)^2 := by
  intro A R
  have hx := ha.trans ha'
  have hy := hc.trans hc'
  have hd' := hy.trans hd
  have h₁ : 6*x^2*y^2 ≤ 6*b^2*d^2 := by gcongr
  have h₂ : 6*x^4 ≤ 6*b^4 := by gcongr
  have h₃ : 640*c^2*a^4 ≤ 640*y^2*x^4 := by gcongr
  have h₄ := sub_nonneg.mpr hp
  have h₅ := sub_nonneg.mpr hq
  have hs : 0 ≤ A := by unfold A; positivity
  have hA : A ≤ 2*x*(z-6*x^2*y^2)+y*(z-6*x^4) :=
    add_le_add (mul_le_mul (by gcongr : 2*a ≤ 2*x) (sub_le_sub_left h₁ z) h₄
      (by positivity)) (mul_le_mul hc' (sub_le_sub_left h₂ z) h₅ hy)
  have hn := p.pos
  have hh := p.cos0
  have hR : 40*n*h*A ≤ R :=
    (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 40*n*h)).trans
      ((p.combine z hz (h₁.trans hp) (h₂.trans hq)).trans (sub_le_sub_left h₃ _))
  calc
    _ ≤ (40*A)^2*(2*d*n*h)^2 :=
      mul_le_mul_of_nonneg_left (p.angle hb hd) (sq_nonneg _)
    _ = (2*d*(40*n*h*A))^2 := by ring
    _ ≤ (2*d*R)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hR (by positivity)) 2

private theorem not_accepted
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ x) (hb : x ≤ b) (hc' : c ≤ y) (hd : y ≤ d) :
    let z := max (max (n^4) (6*b^2*d^2)) (6*b^4)
    let A := 2*a*(z-6*b^2*d^2)+c*(z-6*b^4)
    let R := 57*n^2*z-17*n^6-640*c^2*a^4
    let D := 4*d^2*n^2-b^2*(4*d-n)^2
    ¬ (n^3 < 4*c*a^2 ∨ 47^2*(4*d^2*n^2) < 50^2*D ∨ (2*d*R)^2 < (40*A)^2*D) := by
  intro z A R D h
  rcases h with h | h | h
  · have hy := hc.trans hc'
    exact (not_lt.mpr p.prod) (h.trans_le (by gcongr))
  · have hh := pow_le_pow_left₀ p.cos0 p.cos1 2
    unfold D at h
    linarith only [h,p.angle hb hd,mul_le_mul_of_nonneg_left hh
      (mul_nonneg (sq_nonneg d) (sq_nonneg n))]
  · exact (not_lt.mpr (p.leaf
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      (le_max_right _ _) ha hc ha' hb hc' hd)) h

end Possible

variable {x y h : ℝ} (p : Possible (N:ℝ) x y h)
include p

private theorem cell_sound {a b c d : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ha' : (a:ℝ) ≤ x) (hb : x ≤ b) (hc' : (c:ℝ) ≤ y) (hd : y ≤ d)
    (ok : cell a b c d = true) : False := by
  apply p.not_accepted (by exact_mod_cast ha) (by exact_mod_cast hc) ha' hb hc' hd
  simp only [cell,decide_eq_true_eq] at ok
  exact_mod_cast ok

private theorem verify_sound {k : ℕ} {a c t : ℤ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ha' : (a:ℝ) ≤ x) (hb : x ≤ (a:ℝ)+t) (hc' : (c:ℝ) ≤ y) (hd : y ≤ (c:ℝ)+t)
    (ok : verify k a c t = true) : False := by
  induction k generalizing a c t with
  | zero =>
    exact cell_sound p ha hc ha' (by push_cast; exact hb) hc' (by push_cast; exact hd) ok
  | succ k ih =>
    simp only [verify,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok | ⟨⟨⟨hll,hlr⟩,hrl⟩,hrr⟩
    · exact cell_sound p ha hc ha' (by push_cast; exact hb) hc' (by push_cast; exact hd) ok
    have hl : (((t/2:ℤ):ℝ)) ≤ (t:ℝ)-((t/2:ℤ):ℝ) := by
      exact_mod_cast (show t/2 ≤ t-t/2 by omega)
    rcases le_total x ((a:ℝ)+((t/2:ℤ):ℝ)) with hx | hx <;>
      rcases le_total y ((c:ℝ)+((t/2:ℤ):ℝ)) with hy | hy
    · exact ih ha hc (by omega) ha' hx hc' hy hll
    · exact ih ha (by omega) (by omega) ha' (by push_cast; linarith)
        (by push_cast; exact hy) (by push_cast; linarith) hlr
    · exact ih (by omega) hc (by omega) (by push_cast; exact hx)
        (by push_cast; linarith) hc' (by push_cast; linarith) hrl
    · exact ih (by omega) (by omega) (by omega) (by push_cast; exact hx)
        (by push_cast; linarith) (by push_cast; exact hy) (by push_cast; linarith) hrr

theorem impossible (hx : x ≤ N) (hy : y ≤ N) : False := by
  apply verify_sound p (by decide) (by decide) (by decide) _ _ _ _ confirmed
  all_goals
    have hx' := p.fst
    have hy' := p.snd
    norm_num [N] at hx hy hx' hy' ⊢
    linarith only [hx,hy,hx',hy']

end
end Borcea.Small.QuarticBisect
