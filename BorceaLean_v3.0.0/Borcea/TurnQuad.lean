import Borcea.TurnDirCode
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Integer upper bounds on powers of the quadratic mean, valid
also when the integrand has a zero on the segment. -/
namespace Borcea.Seven.Turn
open Central
noncomputable section

abbrev rd (x : ℕ) : ℝ := (x:ℝ)/10000000000

def quad (u x : ℝ) : ℝ := 1-2*x*u+x^2

theorem quad_nonneg {u : ℝ} (hu : u ≤ 1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ quad u x := by
  unfold quad
  nlinarith [sq_nonneg (1-x)]

theorem quad_between {x a b u : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    quad u x ≤ max (quad u a) (quad u b) := by
  unfold quad
  rcases le_total x u with h|h
  · apply le_max_of_le_left
    nlinarith
  · apply le_max_of_le_right
    nlinarith

theorem rd_nonneg (p : ℕ) : 0 ≤ rd p := by unfold rd; positivity
theorem rd_mono {a b : ℕ} (h : a ≤ b) : rd a ≤ rd b := by unfold rd; gcongr

namespace Dir

structure Good (v : Dir) : Prop where
  D : 0 < v.D
  N : 0 < v.N
  eq : v.s^2+v.c^2 = v.D^2

def sin (v : Dir) : ℝ := v.s/(v.D:ℝ)
def cos (v : Dir) : ℝ := v.c/(v.D:ℝ)
def step (v : Dir) (a : ℝ) := a*v.cos/v.N
def low (v : Dir) (d : Region) := v.cos*rd d.l + v.sin*rd d.i

variable {v : Dir} {d : Region} {u a x : ℝ}

theorem sin_nonneg (v : Dir) : 0 ≤ v.sin := by unfold sin; positivity
theorem cos_nonneg (v : Dir) : 0 ≤ v.cos := by unfold cos; positivity

theorem trig (hv : v.Good) : v.sin^2+v.cos^2=1 := by
  have hd : (v.D:ℝ) ≠ 0 := by exact_mod_cast hv.D.ne'
  have he : (v.s:ℝ)^2 + v.c^2 = (v.D:ℝ)^2 := by exact_mod_cast hv.eq
  rw [sin,cos,div_pow,div_pow,← add_div,he,div_self (pow_ne_zero 2 hd)]

theorem tpos (hv : v.Good) : 0 < v.T := by
  have := hv.D
  have := hv.N
  unfold T S
  positivity

theorem step_cast (v : Dir) (b j : ℕ) : v.step (rd b)*j = ((b*v.c*j:ℕ):ℝ) / v.T := by
  unfold step cos rd T S
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem step_nonneg (v : Dir) (ha : 0 ≤ a) : 0 ≤ v.step a := by
  unfold step cos
  positivity

theorem step_mono (v : Dir) {a b : ℝ} (h : a ≤ b) : v.step a ≤ v.step b :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h v.cos_nonneg) (by positivity)

theorem step_full (hv : v.Good) (a : ℝ) : v.step a * v.N = a*v.cos := by
  unfold step
  exact div_mul_cancel₀ _ (by exact_mod_cast hv.N.ne')

private theorem sub_upper (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (show (a:ℝ) ≤ b by exact_mod_cast h)).trans (Nat.cast_nonneg _)
  · exact (Nat.cast_sub h).symm.le

private theorem q_upper (hv : v.Good) (hu : v.low d ≤ u) (b : ℕ) :
    quad u ((b:ℝ)/v.T) ≤ (v.q d b:ℝ)/(v.T:ℝ)^2 := by
  have ht : (0:ℝ)<v.T := by exact_mod_cast tpos hv
  have hd : (v.D:ℝ) ≠ 0 := by exact_mod_cast hv.D.ne'
  have hn : (v.N:ℝ) ≠ 0 := by exact_mod_cast hv.N.ne'
  have he : v.low d = (((v.c*d.l+v.s*d.i)*v.N:ℕ):ℝ)/v.T := by
    unfold low rd T S sin cos
    push_cast
    field_simp
  rw [he] at hu
  apply le_trans (b := quad ((((v.c*d.l+v.s*d.i)*v.N:ℕ):ℝ)/v.T) ((b:ℝ)/v.T))
  · unfold quad
    gcongr
  have h := sub_upper (v.T^2+b^2) (2*b*(v.c*d.l+v.s*d.i)*v.N)
  unfold q quad
  rw [le_div_iff₀ (by positivity)]
  push_cast at h ⊢
  convert h using 1
  field_simp
  ring

theorem edge_upper (hv : v.Good) (hu : v.low d ≤ u) (ha : rd d.a ≤ a)
    (hb : a ≤ rd d.b) (j : ℕ) :
    quad u (v.step a*j) ≤ (v.edge d j:ℝ)/(v.T:ℝ)^2 := by
  have hx := quad_between (u:=u)
    (mul_le_mul_of_nonneg_right (v.step_mono ha) (Nat.cast_nonneg (α:=ℝ) j))
    (mul_le_mul_of_nonneg_right (v.step_mono hb) (Nat.cast_nonneg (α:=ℝ) j))
  rw [step_cast,step_cast] at hx
  refine hx.trans (max_le ((q_upper hv hu _).trans ?_) ((q_upper hv hu _).trans ?_))
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (sq_nonneg _)

theorem edgeBound_upper (hv : v.Good) {f x : ℝ} {p k : ℕ} (hf : f^2 ≤ x^k)
    (hx : 0 ≤ x) (hp : x ≤ (p:ℝ)/(v.T:ℝ)^2) :
    f ≤ rd (v.edgeBound p k) := by
  have h0 : (0:ℝ) < v.T := by exact_mod_cast tpos hv
  have H : 0 < (v.T^2)^k := by have := tpos hv; positivity
  have hb : p^k*S^2 / (v.T^2)^k < (v.edgeBound p k)^2 :=
    Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hc := (Nat.div_lt_iff_lt_mul H).mp hb
  apply le_of_sq_le_sq _ (rd_nonneg _)
  apply (hf.trans (pow_le_pow_left₀ hx hp k)).trans
  unfold rd
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold S at hc
  exact_mod_cast hc.le

end Dir
end
end Borcea.Seven.Turn
