import Borcea.AngleIdentities
import Borcea.UnitRadius
import Borcea.SmallMean

/-! # Producing the angular configuration from any failure

A change of coordinates sends each chosen pair of roots to zero and
one. The unit disk theorem then bounds every reflected reciprocal.
The lower bound for critical reciprocals follows from convexity via
the stochastic weights of a compression.
-/
namespace Borcea.Small.Angle
variable {m : ℕ} (r : Residual m)

private theorem root_lower (hu : m ≤ 5) (i : Fin m) : 1 ≤ ‖(r.a:ℂ)-r.y i‖ := by
  let a := (r.a:ℂ)
  have hn : r.y i-a ≠ 0 := by
    intro e
    have h := r.missed _ (repeated_target_critical a r.y i (sub_eq_zero.mp e))
    norm_num [a] at h
  let s := (r.y i-a)⁻¹
  let t := -(s*a)
  have hs : s ≠ 0 := inv_ne_zero hn
  have ha : affinePoint s t a = 0 := by simp [affinePoint,t]
  have hv (u : ℂ) : affinePoint s t u = s*(u-a) := by
    rw [mul_sub,sub_eq_add_neg]; rfl
  have hi : affinePoint s t (r.y i) = 1 := (hv _).trans (inv_mul_cancel₀ hn)
  obtain ⟨z,hz,hz'⟩ := unit_critical r.degree hu
    (fun j => affinePoint s t (r.y j)) ⟨i,hi⟩
  have hf := critical_factorization_affine r.factors s t hs
  change affinePoint s t (r.a:ℂ) = 0 at ha
  rw [ha] at hf
  obtain ⟨j,hj⟩ := factorization_covers_critical7 _ _ _ hf z hz
  change affinePoint s t (r.w j) = z at hj
  rw [← hj,hv,norm_mul,show ‖s‖ = ‖r.y i-a‖⁻¹ from norm_inv _,
    inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one] at hz'
  rw [norm_sub_rev]
  exact (r.missed _ (critical_of_factorization _ _ _ r.factors j)).trans hz'

private theorem root_upper (i : Fin m) : ‖(r.a:ℂ)-r.y i‖ ≤ (m:ℝ)+1 := by
  have h := other_root_le_budget r.y 0 i
  rw [sub_zero] at h
  rw [← r.budget,totalBudget,sub_zero]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl h)

private theorem critical_upper (i : Fin m) : ‖(r.a:ℂ)-r.w i‖ ≤ (m:ℝ)+1 := by
  obtain ⟨w,hw,⟨p⟩⟩ := malamud_pereira8C (r.a:ℂ) r.y
  obtain ⟨j,hj⟩ := factorization_covers_critical7 _ _ _ hw _
    (critical_of_factorization _ _ _ r.factors i)
  have hv (k : Fin (m+1)) : ‖allRoots8 (r.a:ℂ) r.y k-(r.a:ℂ)‖ ≤ (m:ℝ)+1 := by
    refine Fin.cases ?_ (fun l => ?_) k
    · rw [allRoots8_zero,sub_self,norm_zero]
      positivity
    · rw [allRoots8_succ,norm_sub_rev]
      exact root_upper r l
  rw [norm_sub_rev,← hj]
  refine (schurWeights_row_norm8 (schurWeights_translate8 p (r.a:ℂ)) j).trans ?_
  calc
    _ ≤ ∑ k, p.p j k*((m:ℝ)+1) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (p.nonneg j k)
    _ = _ := by rw [← Finset.sum_mul,p.row_sum,one_mul]

private theorem low (hu : m ≤ 5) :
    (∑ i, reciprocal8 r.a r.y i).re ≤ (meanCap m : ℝ)/1000000000*(m:ℝ) := by
  have h := r.mean_le_R.trans (r.small_mean_lt hu).le
  have hs : (m:ℂ)*primitiveMean r.a r.w = 2*∑ i, reciprocal8 r.a r.y i := by
    rw [primitiveMean,mul_div_cancel₀ _ (by exact_mod_cast r.positive_degree.ne')]
    exact reciprocal_first r
  have hn := congrArg norm hs
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat] at hn
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
  refine (Complex.re_le_norm _).trans ?_
  unfold smallThreshold at hh
  unfold meanCap
  split_ifs at hh ⊢ <;> norm_num at * <;> linarith only [hn,hh]

private theorem lower_inv {u : ℂ} (hl : 1 ≤ ‖u‖) (hu : ‖u‖ ≤ (m:ℝ)+1) :
    1/((m:ℝ)+1) ≤ ‖u⁻¹‖ := by
  rw [norm_inv,one_div]
  exact inv_anti₀ (zero_lt_one.trans_le hl) hu

theorem config_of_residual (hl : 3 ≤ m) (hu : m ≤ 5) (r : Residual m) :
    Nonempty (Config m) := by
  have hy := root_lower r hu
  refine ⟨⟨r.a,reciprocal8 r.a r.y,reciprocal8 r.a r.w,⟨hl,hu⟩,r.pos,r.outer,
    primitive_reciprocal_le hy,primitive_reciprocal_le r.closed,
    fun i => lower_inv (hy i) (root_upper r i),fun i => lower_inv (r.closed i) (critical_upper r i),
    ?_,?_,low r hu,reciprocal_first r,reciprocal_centroid r,reciprocal_log r hy,
    reciprocal_identity r hy⟩⟩
  · have hb := r.budget
    simp only [totalBudget,otherBudget,sub_zero,Complex.norm_of_nonneg r.pos.le] at hb
    simp only [reciprocal8,inv_inv,sub_right_comm (r.a:ℂ) _ (r.a:ℂ),sub_self,zero_sub,norm_neg]
    linarith only [hb]
  · simp only [reciprocal8,inv_inv,sub_right_comm (r.a:ℂ) _ (r.a:ℂ),sub_self,zero_sub,norm_neg]
    exact r.sum_norm

end Borcea.Small.Angle
