import Borcea.FarPolyApply
import Borcea.FarPolyCert

/-!
# The uniform lower bound for the diagonal in Section 4

A Cayley transformation of the unit disk gives three nonnegative
variables a = Re w, y = m - 80 and t = (Im w)². The cleared inequality
is a polynomial in these three variables. Every coefficient in a,y
is nonnegative as a function of t, by the checked half-line tests.
Continuity includes the omitted endpoint of the Cayley transformation.
-/
open Metric
namespace Borcea.Far
noncomputable section
open Check

private theorem cayley {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    ∃ a b : ℝ, 0 ≤ a ∧
      z*((a:ℂ)+(b:ℂ)*Complex.I+1) = -(R:ℂ)*((a:ℂ)+(b:ℂ)*Complex.I-1) := by
  have hr := (norm_nonneg z).trans_lt hz
  have hd : (R:ℂ)+z ≠ 0 := by
    intro h
    rw [show z = -(R:ℂ) by linear_combination h,norm_neg,Complex.norm_of_nonneg hr.le] at hz
    exact (lt_irrefl _ hz)
  let w := ((R:ℂ)-z)/((R:ℂ)+z)
  have he : z*(w+1) = -(R:ℂ)*(w-1) := by
    unfold w
    field_simp
    ring
  have ht : ‖w-1‖ ≤ ‖w+1‖ := by
    have h := congrArg norm he
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg hr.le] at h
    exact le_of_mul_le_mul_left (h.symm.trans_le (mul_le_mul_of_nonneg_right hz.le
      (norm_nonneg _))) hr
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at hs
  refine ⟨w.re,w.im,by linarith only [hs],?_⟩
  rw [Complex.re_add_im]
  exact he

private theorem diag_open {m h k : ℕ} (hm : 80 ≤ m) (he : m = h+k)
    (hp : 1 ≤ k) (hk : k ≤ 8) {z : ℂ} (hz : ‖z‖ < (m:ℝ)*r k) :
    27/100 ≤ ‖(diag h k).eval z‖ := by
  obtain ⟨a,b,ha,hz'⟩ := cayley hz
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at hz'
  have hy : 0 ≤ (m:ℝ)-80 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hcert := proved hp hk a _ b ha hy
  obtain ⟨hd,_,hq⟩ := match_run
    (fun j _ => denominator ha hp hk he j) (fun j _ => numerator hp hk he hz' j) k le_rfl
  rw [hq, norm_mul, ← diag_eval] at hcert
  exact le_of_mul_le_mul_left ((mul_comm _ _).trans_le hcert) (norm_pos_iff.mpr hd)

/-- Uniform diagonal estimate for all m ≥ 80, including the empty
selection. No complex root counts or floating point data are needed. -/
theorem diag_large {m h k : ℕ} (hm : 80 ≤ m) (he : m = h+k) (hk : k ≤ 8)
    {z : ℂ} (hz : ‖z‖ ≤ (m:ℝ)*r k) :
    27/100 ≤ ‖(diag h k).eval z‖ := by
  by_cases hk' : k = 0
  · subst k
    rw [diag_eval]
    norm_num
  have hp : 1 ≤ k := by omega
  have hR : 0 < (m:ℝ)*r k := by
    have hm' : 0 < m := by omega
    have hk₁ : 0 < (k:ℝ) := by exact_mod_cast hp
    refine mul_pos (by positivity) (lt_min ?_ (by norm_num))
    exact div_pos (by linarith) hk₁
  have hc : IsClosed {x : ℂ | 27/100 ≤ ‖(diag h k).eval x‖} :=
    isClosed_le continuous_const (diag h k).continuous.norm
  have ho : ball (0:ℂ) ((m:ℝ)*r k) ⊆ {x : ℂ | 27/100 ≤ ‖(diag h k).eval x‖} :=
    fun x hx => diag_open hm he hp hk (by simpa using hx : ‖x‖ < (m:ℝ)*r k)
  have ht := closure_minimal ho hc
  rw [closure_ball _ hR.ne'] at ht
  exact ht (by simpa using hz : z ∈ closedBall (0:ℂ) ((m:ℝ)*r k))

end
end Borcea.Far
