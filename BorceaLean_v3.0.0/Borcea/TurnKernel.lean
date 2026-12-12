import Borcea.Derivative
import Borcea.TurnQuad

/-! Product differentiation without logarithmic derivatives.
The derivative estimate on affine products bounds the sum of products
with one factor removed. This avoids any loss at a vanishing factor. -/
open Polynomial
namespace Borcea.Seven.Turn
noncomputable section
variable {m : ℕ} {q : Fin m → ℂ} {u x : ℝ}

def L (q : Fin m → ℂ) (x : ℝ) : ℂ := ∏ i, (1 - (x:ℂ)*q i)

def H (q : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, (1 - (x:ℂ)*q j)) * q i ^ 2

theorem contL (q : Fin m → ℂ) : Continuous (L q) := by
  unfold L
  fun_prop

theorem contH (q : Fin m → ℂ) : Continuous (H q) := by
  unfold H
  fun_prop

theorem derivL (q : Fin m → ℂ) (x : ℝ) :
    HasDerivAt (L q) (-((∑ i, q i)*L q x + (x:ℂ)*H q x)) x := by
  let f (i : Fin m) (v : ℝ) : ℂ := 1-(v:ℂ)*q i
  have fh (i : Fin m) : HasDerivAt (f i) (-q i) x := by
    simpa [f] using ((hasDerivAt_id' x).ofReal_comp.mul_const (q i)).const_sub (1 : ℂ)
  have hp := HasDerivAt.finset_prod (u := Finset.univ) (f := f) (f' := fun i => -q i)
    (fun i _ => fh i)
  have he : (∏ i, f i) = L q := by
    funext v
    simp [Finset.prod_apply,f,L]
  rw [he] at hp
  convert hp using 1
  rw [Finset.sum_mul,H,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hg : L q x = (∏ j ∈ Finset.univ.erase i, f j x)* f i x :=
    (Finset.prod_erase_mul _ (fun j => f j x) hi).symm
  rw [hg,smul_eq_mul]
  unfold f
  ring

private theorem squares (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hu : u = (∑ i, (q i).re) / (m:ℝ)) (x : ℝ) :
    (∑ i, ‖1 - (x:ℂ)*q i‖^2) ≤ (m:ℝ)*quad u x := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp (j : Fin m) : ‖1 - (x:ℂ)*q j‖^2 ≤ 1 - 2*x*(q j).re + x^2 := by
    have he : ‖1 - (x:ℂ)*q j‖^2 = 1 - 2*x*(q j).re + x^2*‖q j‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [he]
    exact add_le_add_left (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hq j))) _
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul,quad,hu]
  field_simp

theorem boundL (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hu : u = (∑ i, (q i).re) / (m:ℝ)) (x : ℝ) :
    ‖L q x‖^2 ≤ quad u x ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [L, norm_prod, ← Finset.prod_pow]
  refine (amgm_fin_pow hm _ (fun _ => sq_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hmR.le)
  exact (div_le_iff₀ hmR).mpr (by rw [mul_comm]; exact squares hm hq hu x)

private theorem affine_sum (hm : 0 < m) (c d : Fin m → ℂ) (hc : (∑ i, ‖c i‖) ≤ (m:ℝ))
    (hd : ∀ i, ‖d i‖ ≤ 1) :
    ‖∑ i, (∏ j ∈ Finset.univ.erase i, c j) * d i‖ ≤ (m:ℝ) := by
  let F (i : Fin m) := C (c i) + C (d i) * X
  have hder : derivative (∏ i, F i) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, F j) * derivative (F i) :=
    derivative_prod (s:=Finset.univ.val) (f:=F)
  have h := affine_product_derivative (k:=1) c d hc hd hm
  rw [Function.iterate_one, hder, eval_finset_sum] at h
  simpa [F,derivative_mul,Polynomial.eval_prod] using h

theorem boundH (hm : 0 < m) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hu : u = (∑ i, (q i).re) / (m:ℝ)) (hu' : u ≤ 9/10) (hx : 0 ≤ x) :
    (‖H q x‖/(m:ℝ))^2 ≤ quad u x ^ (m-1) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let t := Real.sqrt (quad u x)
  have h0 : 0 < quad u x := by unfold quad; nlinarith [sq_nonneg (x-9/10)]
  have ht : 0 < t := Real.sqrt_pos.mpr h0
  have ht2 : t^2 = quad u x := Real.sq_sqrt h0.le
  let c (i : Fin m) := (1-(x:ℂ)*q i)/(t:ℂ)
  have hc : (∑ i, ‖c i‖) ≤ (m:ℝ) := by
    simp only [c, norm_div, Complex.norm_of_nonneg ht.le, ← Finset.sum_div]
    rw [div_le_iff₀ ht]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*t by positivity)).mp
    have hi := Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => sq_nonneg (‖1-(x:ℂ)*q i‖-t))
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hi
    have h := squares hm hq hu x
    rw [← ht2] at h
    linarith
  have hd (i : Fin m) : ‖q i ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq i)
  have hi := affine_sum hm c _ hc hd
  have he : (∑ i, (∏ j ∈ Finset.univ.erase i, c j) * q i^2) =
      H q x / (t:ℂ)^(m-1) := by
    rw [H,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    ring
  rw [he,norm_div,norm_pow,Complex.norm_of_nonneg ht.le,div_le_iff₀ (by positivity)] at hi
  have h : ‖H q x‖/(m:ℝ) ≤ t^(m-1) :=
    (div_le_iff₀ hmR).mpr (by rw [mul_comm]; exact hi)
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [←pow_mul,mul_comm, pow_mul,ht2]

end
end Borcea.Seven.Turn
