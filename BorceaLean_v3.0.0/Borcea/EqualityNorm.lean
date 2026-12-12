import Borcea.Normalize
import Borcea.NearMedian

/-! Normalize a failure of the strict first-variance inequality.
A similarity preserves both exceptional configurations. In positive
variance the selected root cannot be a median by the strict product
estimate already proved in NearMedian. -/

namespace Borcea

variable {m : ℕ}

private theorem similarity_bijective (s t : ℂ) (hs : s ≠ 0) :
    Function.Bijective (affinePoint s t) := by
  constructor
  · intro x y h
    unfold affinePoint at h
    exact mul_left_cancel₀ hs (add_right_cancel h)
  · intro z
    refine ⟨(z-t)/s, ?_⟩
    rw [affinePoint, mul_div_cancel₀ _ hs, sub_add_cancel]

theorem constant_roots_affine_iff (y : Fin m → ℂ) (s t : ℂ) (hs : s ≠ 0) :
    (∃ d, ∀ i, affinePoint s t (y i) = d) ↔ ∃ d, ∀ i, y i = d := by
  obtain ⟨hinj, hsurj⟩ := similarity_bijective s t hs
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨u, rfl⟩ := hsurj d
    exact ⟨u, fun i => hinj (hd i)⟩
  · rintro ⟨d, hd⟩
    exact ⟨affinePoint s t d, fun i => congrArg (affinePoint s t) (hd i)⟩

/-- A factorization concentrated at one point is equivalent to every
critical point equalling that point, including repeated critical points. -/
theorem constant_critical_factorization_iff (a : ℂ) (y : Fin m → ℂ) (b : ℂ) :
    CriticalFactorization a y (fun _ => b) ↔ ∀ z, Critical a y z → z = b := by
  constructor
  · intro hf z hz
    obtain ⟨_, he⟩ := factorization_covers_critical7 a y _ hf z hz
    exact he.symm
  · intro h
    obtain ⟨w, hw⟩ := exists_critical_factorization a y
    have he : w = fun _ => b :=
      funext fun i => h _ (critical_of_factorization a y w hw i)
    rwa [he] at hw

theorem constant_criticals_affine_iff (a : ℂ) (y : Fin m → ℂ) (s t : ℂ) (hs : s ≠ 0) :
    (∃ b, CriticalFactorization (affinePoint s t a)
      (fun i => affinePoint s t (y i)) (fun _ => b)) ↔
    ∃ b, CriticalFactorization a y (fun _ => b) := by
  obtain ⟨hinj, hsurj⟩ := similarity_bijective s t hs
  simp_rw [constant_critical_factorization_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := hsurj b
    exact ⟨u, fun z hz => hinj (hb _ ((critical_affine_iff a y s t z hs).mpr hz))⟩
  · rintro ⟨b, hb⟩
    refine ⟨affinePoint s t b, ?_⟩
    intro z hz
    obtain ⟨w, rfl⟩ := hsurj z
    exact congrArg (affinePoint s t) (hb w ((critical_affine_iff a y s t w hs).mp hz))

/-- With the two exceptional configurations removed, weak exclusion of
the unit disk is preserved by normalization at a geometric median. -/
theorem normalize_equality (hm : 3 ≤ m) (a : ℂ) (y : Fin m → ℂ) (c : ℂ)
    (hmed : IsGeometricMedian a y c)
    (hd : ∀ z, Critical a y z → totalBudget a y c ≤ ((m : ℝ)+1)*‖z-a‖)
    (hne : ¬ ∃ d, ∀ i, y i = d)
    (hreg : ¬ ∃ b, CriticalFactorization a y (fun _ => b)) :
    ∃ (A : ℝ) (Y : Fin m → ℂ), 0 < A ∧ totalBudget (A:ℂ) Y 0 = (m:ℝ)+1 ∧
      IsGeometricMedian (A:ℂ) Y 0 ∧ (∀ z, Critical (A:ℂ) Y z → 1 ≤ ‖z-(A:ℂ)‖) ∧
      (¬ ∃ d, ∀ i, Y i = d) ∧ (¬ ∃ b, CriticalFactorization (A:ℂ) Y (fun _ => b)) := by
  have ht : 0 < totalBudget a y c := by
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, y i = c from fun h => hne ⟨c, h⟩)
    apply add_pos_of_nonneg_of_pos (norm_nonneg _)
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j => ‖y j-c‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hac : 0 < ‖a-c‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    subst c
    obtain ⟨z, hz, hlt⟩ := strict_borcea_at_target_centre (by omega) a y ht
    exact (hd z hz).not_gt hlt
  let R := ((m:ℝ)+1) / totalBudget a y c
  have hR : 0 < R := div_pos (by positivity) ht
  obtain ⟨s, hs, hnorm, hreal⟩ := exists_normalizing_scalar (a-c) R hR
  let t := -(s*c)
  have hc : affinePoint s t c = 0 := by simp [affinePoint,t]
  have ha : affinePoint s t a = ((R*‖a-c‖:ℝ):ℂ) := by
    rw [← hreal]
    unfold affinePoint t
    ring
  have hb := totalBudget_affine a y c s t
  have hmed' := hmed.affine s t hs
  have hreg' := mt (constant_criticals_affine_iff a y s t hs).mp hreg
  rw [ha] at hb hmed' hreg'
  rw [hc] at hb hmed'
  rw [hnorm, show R*totalBudget a y c = (m:ℝ)+1 from div_mul_cancel₀ _ ht.ne'] at hb
  refine ⟨R*‖a-c‖, fun i => affinePoint s t (y i), mul_pos hR hac, hb, hmed', ?_,
    mt (constant_roots_affine_iff y s t hs).mp hne, hreg'⟩
  intro z hz
  obtain ⟨w, rfl⟩ := (similarity_bijective s t hs).2 z
  rw [← ha] at hz
  have h := mul_le_mul_of_nonneg_left (hd w ((critical_affine_iff a y s t w hs).mp hz))
    (norm_nonneg s)
  rw [← totalBudget_affine, mul_left_comm, ← norm_mul, ← affine_difference, ha, hc, hb] at h
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)+1 by positivity)).mp
  rwa [mul_one]

end Borcea
