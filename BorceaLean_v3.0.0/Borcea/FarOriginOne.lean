import Borcea.FarOriginOneScalar
import Borcea.FarOriginOneCheck
import Borcea.FarFiniteOne

/-! Rank one. The general estimate uses just two triangle inequalities.
Only m = 6, 7 need the interval computation. -/
namespace Borcea.Far.FiniteSplit
noncomputable section

theorem sep_two {m : ℕ} (hm : 8 ≤ m) : 3 ≤ sep m 2 := by
  by_cases h : m ≤ 28
  · interval_cases m <;> norm_num [sep,sepEntry,separators,List.getD]
  · have he : separators m = [375,375,375,375,355,320,260,189,119,102] := by
      unfold separators
      split <;> try omega
      rw [if_neg h]
    norm_num [sep,sepEntry,he,List.getD]

variable {m h : ℕ} (d : FiniteSplit m 1 h)

theorem one_lower (hm : 8 ≤ m) :
    max (((m:ℝ)-1)/2) d.U/m ≤ ‖1+d.y 0/(m:ℂ)‖ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [div_le_iff₀ hp, mul_comm _ (m:ℝ), ← Complex.norm_natCast, ← norm_mul,
      mul_add, mul_one, mul_div_cancel₀ _ (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℂ) ≠ 0), Complex.norm_natCast]
  refine max_le ?_ ?_
  · have hn := norm_sub_norm_le ((m:ℂ)+1) ((d.a:ℂ)*reciprocal8 d.a d.b 0)
    have he : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by simpa using Complex.norm_natCast (m+1)
    rw [he,norm_mul,Complex.norm_of_nonneg d.a_nonneg, add_sub_assoc (m:ℂ)] at hn
    change _ ≤ ‖(m:ℂ)+d.y 0‖ at hn
    linarith only [hn,d.outer,mul_le_of_le_one_right d.a_nonneg
      (primitive_reciprocal_le (a:=d.a) (w:=d.b) (fun i => (d.near i).1) 0)]
  · have hn := norm_sub_norm_le (m:ℂ) (-d.y 0)
    rw [Complex.norm_natCast,norm_neg,sub_neg_eq_add] at hn
    linarith only [hn,d.y_cost]

theorem one_rank_eight (hm : 8 ≤ m) (hlo : d.lo=sep m 2) : farM m (outerCut m) < ‖d.Z‖ := by
  have ht : 3 ≤ d.T := (sep_two hm).trans (hlo.symm.trans_le d.Tlo)
  obtain ⟨hv, hu⟩ := d.rho_three ht
  have hs := one_scalar (show 8 ≤ (m:ℝ) by exact_mod_cast hm) d.ρ_nonneg hu hv
  have hh := norm_sub_norm_le (1+d.y 0/(m:ℂ)) d.Z
  rw [norm_sub_rev] at hh
  linarith only [d.one_lower hm,hs,d.one_error,hh,farM_eight hm]

theorem one_rank (hm : 6 ≤ m) (hlo : d.lo=sep m 2) (hhi : d.hi=sep m 1) :
    farM m (outerCut m) < ‖d.Z‖ := by
  by_cases h8 : 8 ≤ m
  · exact d.one_rank_eight h8 hlo
  have hs := d.size
  interval_cases m
  · have hh : h=5 := by omega
    subst h
    exact (d.checked_rank hlo hhi linearDisk_sound one_first).sound
  · have hh : h=6 := by omega
    subst h
    exact (d.checked_rank hlo hhi linearDisk_sound one_second).sound

end
end Borcea.Far.FiniteSplit
