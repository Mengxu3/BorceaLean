import Borcea.MeanRadiusCubic
import Borcea.MomentBounds

/-!
# The finite radius comparisons for the second-moment argument, §2

The recurrence evaluates even powers exactly. For the odd powers
the constants 9/10 and 4/5 in the AM–GM inequality apply to the
larger and smaller disk, respectively. Thus no floating point
evaluation of the integral or of a radical is needed.
-/

open Real
namespace Borcea
open BoxCheck
noncomputable section

private def evenE (l a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (l+a)^(n+1) + (2*(n:ℝ)+2)/(2*(n:ℝ)+1)*l*evenE l a n

private theorem evenE_exact {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (n : ℕ) :
    meanH (2*n) l a = evenE l a n := by
  induction n with
  | zero => simp [evenE]
  | succ n ih =>
    rw [Nat.mul_succ, meanH_even n hl ha, ih, evenE]

private def upperE (m : ℕ) (l a s : ℝ) : ℝ :=
  if m % 2 = 0 then evenE l a (m/2) else
    ((m:ℝ)+1)/(2*s)*(s^2*evenE l a (m/2)/(m:ℝ)+evenE l a (m/2+1)/((m:ℝ)+2))

private theorem upperE_le {l a s : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hs : 0 < s) (m : ℕ) :
    meanH m l a ≤ upperE m l a s := by
  unfold upperE
  split_ifs with h
  · rw [← evenE_exact hl ha, show 2*(m/2) = m by omega]
  · rw [← evenE_exact hl ha, ← evenE_exact hl ha, Nat.mul_succ]
    have he : (2*(m/2):ℕ)+1=m := by omega
    have hh := meanH_odd (2*(m/2)) hl ha hs
    rw [he] at hh
    have h' : (↑(2*(m/2):ℕ):ℝ)+1=(m:ℝ) := by exact_mod_cast he
    rw [show (m:ℝ)+1=(↑(2*(m/2):ℕ):ℝ)+2 by linarith,
        show (m:ℝ)+2=(↑(2*(m/2):ℕ):ℝ)+3 by linarith, ← h']
    exact hh

private def cert (m : ℕ) : Prop :=
  let h := 1-1/(2*(m:ℝ))
  let L := momentL m
  let K := momentK m
  let k := (momentZ m : ℝ)/1000*K
  let u : ℝ := if m=6 then 96/100 else 99/100
  0 ≤ L ∧ 0 ≤ K ∧ 0 ≤ k ∧ 0 ≤ h ∧ 0 ≤ u ∧ h ≤ u^2 ∧ h^m ≤ (78/100:ℝ)^2 ∧
    K * upperE m L (K^2*h) (9/10) < 934/1000 ∧
    u * (k*upperE m L (k^2*h) (4/5)+78/100) < 934/1000

set_option maxHeartbeats 750000 in
private theorem case6 : cert 6 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case7 : cert 7 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case8 : cert 8 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case9 : cert 9 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case10 : cert 10 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case11 : cert 11 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case12 : cert 12 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case13 : cert 13 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case14 : cert 14 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

set_option maxHeartbeats 750000 in
private theorem case15 : cert 15 := by
  norm_num [cert,momentL,momentK,momentZ,upperE,evenE]

theorem meanH_nonneg {l a : ℝ} (m : ℕ) (hl : 0 ≤ l) (ha : 0 ≤ a) : 0 ≤ meanH m l a := by
  unfold meanH
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v _
  exact Real.rpow_nonneg (by positivity) _

private theorem finite_of_cert {m : ℕ} (hc : cert m) :
    let h := 1-1/(2*(m:ℝ))
    let L := momentL m
    let K := momentK m
    let k := (momentZ m : ℝ)/1000*K
    K * meanH m L (K^2*h) < 934/1000 ∧
    √h * (k*meanH m L (k^2*h)+h^((m:ℝ)/2)) < 934/1000 := by
  intro h L K k
  let u : ℝ := if m=6 then 96/100 else 99/100
  obtain ⟨hl,hK,hk,hh,hu,hs,hp,ha,hb⟩ := hc
  have hq : h^((m:ℝ)/2) ≤ 78/100 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 78/100)
    rw [← Real.rpow_mul_natCast hh, show ((m:ℝ)/2)*(↑(2:ℕ):ℝ)=m by push_cast; ring,
      Real.rpow_natCast]
    exact hp
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upperE_le hl (by positivity)
      (by norm_num : (0:ℝ) < 9/10) m) hK) ha
  · have h₁ : √h ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hs⟩
    have h₂ := upperE_le hl (by positivity : 0 ≤ k^2*h) (by norm_num : (0:ℝ) < 4/5) m
    have hn : 0 ≤ meanH m L (k^2*h) := meanH_nonneg m hl (by positivity)
    exact lt_of_le_of_lt (mul_le_mul h₁ (add_le_add (mul_le_mul_of_nonneg_left h₂ hk) hq)
      (add_nonneg (mul_nonneg hk hn) (Real.rpow_nonneg hh _)) hu) hb

/-- Both integral comparisons at the two radii, from degree seven
through degree sixteen inclusive. -/
theorem meanH_finite {m : ℕ} (hm : 6 ≤ m) (hn : m ≤ 15) :
    let h := 1-1/(2*(m:ℝ))
    let L := momentL m
    let K := momentK m
    let k := (momentZ m : ℝ)/1000*K
    K * meanH m L (K^2*h) < 934/1000 ∧
    √h * (k*meanH m L (k^2*h)+h^((m:ℝ)/2)) < 934/1000 := by
  apply finite_of_cert
  interval_cases m
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15

end
end Borcea
