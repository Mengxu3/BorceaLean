import Borcea.NearMesh
import Borcea.NearDecay

/-! Comparison of each mesh contribution with the natural-number cost. -/
namespace Borcea.Near
open Real Set
noncomputable section

theorem kDen_pos {k y : ℕ} (hk : k ≤ 60) (hy : y ≤ 200) : 0 < kDen k y := by
  have hk' := Nat.sub_pos_of_lt (show 81*k*k < 25000000 from
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hk) hk) (by decide))
  have hy' := Nat.sub_pos_of_lt (show 81*y*y < 25000000 from
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hy) hy) (by decide))
  unfold kDen
  positivity

theorem kernel_exact (t : ℕ) {k y : ℕ} (hk : k ≤ 60) (hy : y ≤ 200) :
    kernel ((t:ℝ)/10000) ((k:ℝ)/200) ((y:ℝ)/200) =
      (kNum t k y:ℝ)/(kDen k y:ℝ) := by
  have hk' : 81*k*k < 25000000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hk) hk) (by decide)
  have hy' : 81*y*y < 25000000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hy) hy) (by decide)
  have hd : 0 < (kDen k y:ℝ) := by exact_mod_cast kDen_pos hk hy
  have h₁ : 0 < 1-(9/25)^2*((k:ℝ)/200)^2 := by
    have h : 81*(k:ℝ)*k < 25000000 := by exact_mod_cast hk'
    linarith
  have h₂ : 0 < 1-(9/25)^2*((y:ℝ)/200)^2 := by
    have h : 81*(y:ℝ)*y < 25000000 := by exact_mod_cast hy'
    linarith
  rw [kernel,div_eq_div_iff (mul_pos h₁ h₂).ne' hd.ne',kNum,kDen]
  push_cast [Nat.cast_sub hk'.le, Nat.cast_sub hy'.le]
  ring

theorem distance_exact (k i : ℕ) :
    (distance k i:ℝ) = |2*(i:ℝ)+1-2*(k:ℝ)| := by
  unfold distance
  rcases le_total (2*i+1) (2*k) with h|h
  · have hh : 2*(i:ℝ)+1 ≤ 2*(k:ℝ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add,Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hh)]
    push_cast
    ring
  · have hh : 2*(k:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero,Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr hh)]
    push_cast
    ring

theorem distance_pos (k i : ℕ) : 0 < (distance k i:ℝ) := by
  have h : 0 < distance k i := by unfold distance; omega
  exact_mod_cast h

theorem piece_bound (p l t : ℕ) {k i : ℕ} (hk : k ≤ 60) (hi : i+1 ≤ 200) :
    kernel ((t:ℝ)/10000) ((k:ℝ)/200) (((i+1:ℕ):ℝ)/200) *
      ((decay p l t i (i+1):ℝ)/1000000000) ≤
    (piece p l t k i:ℝ) / ((distance k i:ℝ)*1000000000) := by
  have hd := distance_pos k i
  rw [kernel_exact t hk hi,le_div_iff₀ (by positivity)]
  unfold piece
  refine le_trans ?_ (div_upper _ _ (kDen_pos hk hi))
  push_cast
  exact le_of_eq (by ring)

theorem total_eq (p l t k b : ℕ) :
    (total p l t k b:ℝ) = ∑ i ∈ Finset.range b, (piece p l t k i:ℝ) := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [total,Nat.cast_add,ih,Finset.sum_range_succ]

variable {m : ℕ} (r : Residual m)

theorem integral_bound (ha : r.a ≤ 9/25)
    {p q l t b k : ℕ} (hp : (p:ℝ)/1000 ≤ (m:ℝ)*r.a^2)
    (hq : (m:ℝ)*r.a^2 ≤ (q:ℝ)/1000)
    (hl : (l:ℝ)/10000 ≤ (primitiveMean r.a r.w).re/r.a)
    (ht : (primitiveMean r.a r.w).re/r.a ≤ (t:ℝ)/10000) (hb : b ≤ 200) (hk : k ≤ 60) :
    (∫ x in (0:ℝ)..(r.a*((b:ℝ)/200)), |x-r.a*((k:ℝ)/200)| *
      partsK r.a r.w 0 (r.a*((k:ℝ)/200)) x * ‖endpointF9 r.a r.w x‖) ≤
      (integral p q l t b k:ℝ)/1000000000 := by
  let C (i : ℕ) := (m:ℝ)*((piece p l t k i:ℝ)/((distance k i:ℝ)*1000000000))
  have hr := r.pos
  refine (integral_steps hr.le (C := C) (k:=k) (fun i _ => by unfold C; positivity) ?_).trans ?_
  · intro i hi x hx
    have hi' : i+1 ≤ 200 := hi.trans_le hb
    have hiR : ((i+1:ℕ):ℝ) ≤ 200 := by exact_mod_cast hi'
    have hkR : (k:ℝ) ≤ 60 := by exact_mod_cast hk
    have hz : x/r.a ∈ Icc ((i:ℝ)/200) (((i+1:ℕ):ℝ)/200) := by
      rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,Nat.cast_succ,mul_comm _ r.a,
        mul_comm ((_+1)/200) r.a]
      exact hx
    have hd := decay_bound r ha hp hl ht hz hi'
    have hu := kernel_bound r ha ht (by positivity) (by positivity : 0 ≤ (k:ℝ)/200)
      (by linarith) ((show 0 ≤ (i:ℝ)/200 by positivity).trans hz.1) hz.2 (by linarith)
    rw [mul_div_cancel₀ _ hr.ne'] at hd hu
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hK : 0 ≤ kernel ((t:ℝ)/10000) ((k:ℝ)/200) (((i+1:ℕ):ℝ)/200) := by
      rw [kernel_exact t hk hi']
      positivity
    refine (mul_le_mul hu hd (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (piece_bound p l t hk hi') (by positivity)
  · have hh : ∀ i : ℕ, r.a^2*|2*(i:ℝ)+1-2*(k:ℝ)| * C i/(2*200^2) =
        (m:ℝ)*r.a^2*(piece p l t k i:ℝ)/(80000*1000000000) := by
      intro i
      rw [← distance_exact]
      unfold C
      have hd := distance_pos k i
      field_simp
      ring
    simp_rw [hh]
    rw [← Finset.sum_div,← Finset.mul_sum,← total_eq]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
      (by norm_num)).trans ?_
    unfold integral
    refine le_trans ?_ (div_le_div_of_nonneg_right (div_upper _ _ (by decide)) (by norm_num))
    rw [Nat.cast_mul]
    push_cast
    exact le_of_eq (by ring)

end
end Borcea.Near
