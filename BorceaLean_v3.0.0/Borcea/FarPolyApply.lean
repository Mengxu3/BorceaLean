import Borcea.FarPolySound
import Borcea.FarPolar
import Borcea.FarSplit

/-!
# From the list recurrence to the diagonal polynomial

The denominator at step j is the preceding denominator times
den(k) (h+2+j) (1+w). The numerator of the last term uses the
factor num(k) m (k-j) (w-1), by the recurrence of the beta integral.
-/
open Finset
namespace Borcea.Far.Check
noncomputable section

variable {h k m : ℕ}

def factor (a y b : ℝ) (s : ℤ) (p : Poly) :=
  (pe a y b p:ℂ)*((a:ℂ)+(b:ℂ)*Complex.I+s)

theorem match_run {a y b : ℝ} {z : ℂ}
    (hd : ∀ j < k, factor a y b 1 (D k j) ≠ 0)
    (hn : ∀ j < k, factor a y b (-1) (N k j) =
      factor a y b 1 (D k j) * (-((k:ℂ)-j)/((h:ℂ)+2+j)*z))
    (j : ℕ) (hj : j ≤ k) :
    ce a y b (run k j).2.1 ≠ 0 ∧
    ce a y b (run k j).2.2 = ce a y b (run k j).2.1 * (Far.b h k j*z^j) ∧
    ce a y b (run k j).1 =
      ce a y b (run k j).2.1 * ∑ i ∈ range (j+1), Far.b h k i*z^i := by
  induction j with
  | zero =>
    have hu : ce a y b (lit 1,[]) = 1 := by
      have hz : pe a y b [] = 0 := rfl
      simp only [ce,pe_lit,hz]
      norm_num
    simp [run,hu]
  | succ j ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih (by omega)
    have h₃ : ce a y b (step (-1) (N k j) (run k j).2.2) =
        ce a y b (step 1 (D k j) (run k j).2.1) * (Far.b h k (j+1)*z^(j+1)) := by
      rw [ce_step, ce_step]
      change factor a y b (-1) (N k j) * _ = factor a y b 1 (D k j) * _ * _
      rw [hn j hj, h₁, b_succ h hj, pow_succ]
      ring
    have he : ce a y b (step 1 (D k j) (run k j).2.1) ≠ 0 := by
      rw [ce_step]
      exact mul_ne_zero (hd j hj) h₀
    simp only [run]
    refine ⟨he,h₃,?_⟩
    rw [ce_add,h₃, sum_range_succ, mul_add, ce_step, ce_step, h₂]
    ring

theorem ratio (hp : 1 ≤ k) (hk : k ≤ 8) : r k = (num k:ℝ)/(den k:ℝ) ∧ 0 < den k := by
  interval_cases k <;> norm_num [r,num,den,min_def]

theorem denominator {a b : ℝ} (ha : 0 ≤ a)
    (hp : 1 ≤ k) (hk : k ≤ 8) (he : m = h+k) (j : ℕ) :
    factor a ((m:ℝ)-80) b 1 (D k j) ≠ 0 := by
  have hh : 82-(k:ℝ)+j+((m:ℝ)-80) = (h:ℝ)+2+j := by rw [he]; push_cast; ring
  have hc : 0 < (den k:ℝ) := by exact_mod_cast (ratio hp hk).2
  have hz : (a:ℂ)+(b:ℂ)*Complex.I+(1:ℤ) ≠ 0 := by
    intro e
    have ht := congrArg Complex.re e
    simp at ht
    linarith
  rw [factor,pe_D,hh]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hz

theorem numerator {a b : ℝ} {z : ℂ}
    (hp : 1 ≤ k) (hk : k ≤ 8) (he : m = h+k)
    (hz : z*((a:ℂ)+(b:ℂ)*Complex.I+1) =
      -((m:ℂ)*(r k:ℂ))*((a:ℂ)+(b:ℂ)*Complex.I-1)) (j : ℕ) :
    factor a ((m:ℝ)-80) b (-1) (N k j) =
      factor a ((m:ℝ)-80) b 1 (D k j) * (-((k:ℂ)-j)/((h:ℂ)+2+j)*z) := by
  have hh : 82-(k:ℝ)+j+((m:ℝ)-80) = (h:ℝ)+2+j := by rw [he]; push_cast; ring
  have hc : (den k:ℂ) ≠ 0 := by exact_mod_cast (ratio hp hk).2.ne'
  have hq : (h:ℂ)+2+j ≠ 0 := by exact_mod_cast (by omega : h+2+j ≠ 0)
  rw [factor,factor,pe_D,pe_N,hh,show 80+((m:ℝ)-80) = m by ring]
  rw [(ratio hp hk).1] at hz
  push_cast at hz ⊢
  field_simp at hz ⊢
  linear_combination ((k:ℂ)-j)*hz

end
end Borcea.Far.Check
