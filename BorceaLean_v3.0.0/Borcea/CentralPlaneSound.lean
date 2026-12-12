import Borcea.CentralPlaneLog
import Borcea.CentralPlaneCubic

/-! # Soundness of the integer interval cover of a critical row -/

namespace Borcea.Central.Plane
noncomputable section

private theorem int_split (v : ℤ) : (v.toNat:ℝ)-((-v).toNat:ℝ) = (v:ℝ) := by
  have h : (v.toNat:ℤ)-((-v).toNat:ℤ) = v := by omega
  exact_mod_cast h

private theorem coeff_W (p : Plane) (t k : ℕ) :
    (p.coeff t k).W =
      2*((t:ℝ)/M)*((p.c:ℝ)/100000000-(p.v:ℝ)/100000000) +
        (t:ℝ)/M*(1-((logHi t k:ℝ)/10000000000-20))-1 := by
  simp only [Coeff.W,coeff,N,M,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
  push_cast
  rw [← int_split p.c]
  ring

private theorem coeff_Z (p : Plane) (t k : ℕ) :
    (p.coeff t k).Z = 2*((t:ℝ)/M)*((p.v:ℝ)/100000000) := by
  simp only [Coeff.Z,coeff,N,M,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
  push_cast
  ring

private theorem coeff_B (p : Plane) (t k : ℕ) :
    (p.coeff t k).B = 2*((t:ℝ)/M)*((p.u:ℝ)/100000000)+2*((p.Y:ℝ)/100) := by
  simp only [Coeff.B,coeff,N,M,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
  push_cast
  rw [← int_split p.u]
  ring

private theorem coeff_e (p : Plane) (t k : ℕ) :
    ((p.coeff t k).e:ℝ)/N = ((p.Y:ℝ)/100)^2 := by
  simp only [coeff,N,Nat.mul_eq,Nat.pow_eq]
  push_cast
  ring

private theorem cell_sound {p : Plane} {l u t k : ℕ} (ha : 0 < p.A)
    (h : cell p l u t k) :
    CriticalRow.Valid ((p.A:ℝ)/100) ((p.Y:ℝ)/100) ((p.u:ℝ)/100000000)
      ((p.c:ℝ)/100000000) ((p.v:ℝ)/100000000) ((l:ℝ)/D) ((u:ℝ)/D) := by
  simp only [cell,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.pow_eq] at h
  obtain ⟨⟨⟨hlu,hl⟩,hu⟩,h⟩ := h
  have ht := lt_of_lt_of_le (by positivity : 0 < 2^k) hl
  have hc := tests_sound (coeff_e p t k) hlu h
  rw [coeff_W,coeff_Z,coeff_B,show ((p.A*65536:ℕ):ℝ)/D = (p.A:ℝ)/100 by
    norm_num [D]; ring] at hc
  have hm : 0 < M := by decide
  have hd : 0 < D := by decide
  exact CriticalRow.Valid.leaf (by positivity) (by positivity) (by positivity)
    (by positivity) (log_upper hl hu) hc

private theorem cover_sound {p : Plane} {cert : List ℕ} {l : ℕ} (ha : 0 < p.A)
    (h : p.cover l cert) :
    CriticalRow.Valid ((p.A:ℝ)/100) ((p.Y:ℝ)/100) ((p.u:ℝ)/100000000)
      ((p.c:ℝ)/100000000) ((p.v:ℝ)/100000000) ((l:ℝ)/D) ((p.A:ℝ)/100+1) := by
  induction cert generalizing l with
  | nil => simp [cover] at h
  | cons z zs ih =>
    simp only [cover,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
    obtain ⟨h,he⟩ := h
    have hv := cell_sound ha h
    rcases he with hu|hu
    · intro R hr hr'
      apply hv R hr
      apply hr'.trans
      have hu' : ((p.A:ℝ)+100)*65536 ≤ right z := by exact_mod_cast hu
      norm_num [D]
      linarith
    · exact hv.join (ih hu)

theorem check_sound (p : Plane) (cert : List ℕ) (h : p.check cert) : p.Good := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ha,h⟩ := h
  unfold Good
  split at h
  next hy =>
    obtain ⟨hu,hc,hv⟩ := of_decide_eq_true h
    have hc' : 0 ≤ (p.c:ℝ) := by exact_mod_cast hc
    rw [hy,hu,hv]
    simp only [Int.cast_zero,Nat.cast_zero,zero_div]
    exact CriticalRow.zero _ (by positivity)
  next hy =>
    apply CriticalRow.of_test (by positivity) (by positivity)
    intro R hr hr'
    apply cover_sound ha h R _ hr'
    apply le_trans _ hr
    rcases le_total p.A 100 with ha|ha
    · apply le_trans _ (le_max_right _ _)
      rw [Nat.cast_mul,Nat.cast_sub ha]
      norm_num [D]
      linarith
    · rw [Nat.sub_eq_zero_of_le ha]
      simp

theorem Valid.good {p : Plane} (h : p.Valid) : p.Good := by
  obtain ⟨cert,h⟩ := h
  exact check_sound p cert h

end
end Borcea.Central.Plane
