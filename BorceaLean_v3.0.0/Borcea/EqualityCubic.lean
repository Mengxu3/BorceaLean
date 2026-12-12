import Borcea.Cubic

/-! # Equality for a selected root of a cubic

When the two other roots differ, the parallelogram argument in
`Cubic` forces *both* displaced critical points onto the bounding circle.
Equality in the triangle inequality then puts them on a common ray.
The exceptional choice of center at the selected root is ruled out by
the product of the critical distances. -/
namespace Borcea

open private cubic_rotation cubic_parallelogram cubic_critical_identity from Borcea.Cubic

private theorem pair_upper {x y z u : ℂ} {R : ℝ}
    (hu : u ≠ 0) (h : (x-z)*(y-z) = u^2)
    (hp : ‖z+u‖ ≤ R) (hm : ‖z-u‖ ≤ R) (hy : R ≤ ‖y‖) : ‖x‖ ≤ R := by
  have hplus : u*x + (x-z)*y = (u+(x-z))*(z+u) := by linear_combination h
  have hminus : u*x - (x-z)*y = (u-(x-z))*(z-u) := by linear_combination -h
  have scale (v w : ℂ) (hw : ‖w‖ ≤ R) : ‖v*w‖^2 ≤ ‖v‖^2*R^2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg _)
  have hsum : 2*(‖u*x‖^2+‖(x-z)*y‖^2) ≤ 2*(‖u‖^2+‖x-z‖^2)*R^2 := by
    rw [← cubic_parallelogram,hplus,hminus,← cubic_parallelogram,
      add_mul (‖u+(x-z)‖^2) (‖u-(x-z)‖^2)]
    exact add_le_add (scale _ _ hp) (scale _ _ hm)
  simp only [norm_mul,mul_pow] at hsum
  have hR := (norm_nonneg _).trans hp
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hy 2) (sq_nonneg ‖x-z‖)
  apply le_of_sq_le_sq _ hR
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hu) 2)
  linarith only [hsum,he]

private theorem at_target {a : ℂ} {y w : Fin 2 → ℂ} (hf : CriticalFactorization a y w)
    (h : ∀ z, Critical a y z → totalBudget a y a ≤ (2+1:ℝ)*‖z-a‖) :
    y 0 = y 1 := by
  obtain ⟨q,hq,hprod⟩ := critical_product_bound (by decide : 0 < 2) a y w hf
  have ht := h q hq
  rw [totalBudget,sub_self,norm_zero,zero_add,otherBudget,Fin.sum_univ_two] at ht
  rw [Fin.prod_univ_two,norm_sub_rev a q,norm_sub_rev a (y 0),norm_sub_rev a (y 1)] at hprod
  norm_num at hprod
  have hs := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) ht 2
  have hz : ‖y 0-a‖+‖y 1-a‖ ≤ 0 := by
    apply le_of_sq_le_sq _ le_rfl
    linarith only [hs,hprod,sq_nonneg (‖y 0-a‖-‖y 1-a‖)]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [show y 0-y 1 = (y 0-a)-(y 1-a) by ring]
  exact (norm_sub_le _ _).trans hz

/-- A sharp cubic has either a double nonselected root or a double critical point. -/
theorem equality_cubic (a : ℂ) (y : Fin 2 → ℂ) (c : ℂ)
    (h : ∀ z, Critical a y z → totalBudget a y c ≤ (2+1:ℝ)*‖z-a‖) :
    (∃ d, ∀ i, y i = d) ∨ ∃ b, CriticalFactorization a y (fun _ => b) := by
  by_cases hy : y 0 = y 1
  · exact Or.inl ⟨y 1,Fin.forall_fin_two.mpr ⟨hy,rfl⟩⟩
  obtain ⟨w,hf⟩ := exists_critical_factorization a y
  have hca : c ≠ a := by
    intro he
    subst c
    exact hy (at_target hf h)
  obtain ⟨t,ht,ht₁,ht₂⟩ := cubic_rotation
  let z := (y 0+y 1)/2-c
  let u := (t-1/2)*(y 0-y 1)
  let x := fun i => 3*w i-2*a-c
  have hu : u ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hy)
    intro he
    rw [he] at ht
    norm_num at ht
  have hid : (x 0-z)*(x 1-z) = u^2 := cubic_critical_identity a y w hf c t ht
  have bound (b d : ℂ) : ‖t*(b-c)+(1-t)*(d-c)‖ ≤ ‖b-c‖+‖d-c‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,ht₁,ht₂,one_mul,le_refl]
  have hp : ‖z+u‖ ≤ otherBudget y c := by
    rw [show z+u = t*(y 0-c)+(1-t)*(y 1-c) by dsimp [z,u];ring,
      otherBudget,Fin.sum_univ_two]
    exact bound _ _
  have hm : ‖z-u‖ ≤ otherBudget y c := by
    rw [show z-u = t*(y 1-c)+(1-t)*(y 0-c) by dsimp [z,u];ring,
      otherBudget,Fin.sum_univ_two,add_comm ‖y 0-c‖]
    exact bound _ _
  have hl (i : Fin 2) : otherBudget y c+‖c-a‖ ≤ ‖x i+(c-a)‖ := by
    rw [show x i+(c-a) = 3*(w i-a) by dsimp [x];ring,norm_mul,Complex.norm_ofNat,
      norm_sub_rev c a,add_comm]
    simpa only [totalBudget,show (2+1:ℝ) = 3 by norm_num] using
      h _ (critical_of_factorization a y w hf i)
  have hlow (i : Fin 2) : otherBudget y c ≤ ‖x i‖ :=
    le_of_add_le_add_right ((hl i).trans (norm_add_le _ _))
  have hx₀ := le_antisymm (pair_upper hu hid hp hm (hlow 1)) (hlow 0)
  have hx₁ := le_antisymm (pair_upper hu ((mul_comm _ _).trans hid) hp hm (hlow 0)) (hlow 1)
  have ray (i : Fin 2) (hi : ‖x i‖ = otherBudget y c) : SameRay ℝ (x i) (c-a) := by
    apply sameRay_iff_norm_add.mpr
    exact le_antisymm (norm_add_le _ _) (hi.symm ▸ hl i)
  have he : x 0 = x 1 :=
    ((ray 0 hx₀).trans (ray 1 hx₁).symm (fun e => (hca (sub_eq_zero.mp e)).elim)).eq_of_norm_eq
      (hx₀.trans hx₁.symm)
  have hw : w 0 = w 1 := by
    dsimp only [x] at he
    linear_combination he/3
  have hw' : w = fun _ => w 1 := funext (Fin.forall_fin_two.mpr ⟨hw,rfl⟩)
  exact Or.inr ⟨w 1,hw' ▸ hf⟩

end Borcea
