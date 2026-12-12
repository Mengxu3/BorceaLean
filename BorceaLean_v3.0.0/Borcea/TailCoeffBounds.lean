import Borcea.TailCoeff
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Sqrt

/-!
# Exact bounds for the high-degree terms in the offset constant

We use the compression inequality through degree eleven. The remaining
terms admit a geometric majorant. In the range of the second moment test
the bound on the whole tail is 1/40 for every degree, so the lower bound
for the offset polynomial can use one constant across the ranges.
-/

namespace Borcea.TailCoeff
open Polynomial Finset
noncomputable section
variable {m : ℕ}

/-- The unsigned part of the expansion beginning with the cubic. -/
def tail (ε : Fin m → ℂ) : ℝ :=
  ∑ j ∈ Icc 3 m, ‖(∏ i, (1+X*C (ε i))).coeff j / (m.choose j : ℂ)‖

/-- A bounded Newton iteration gives a cheap candidate in kernel reduction.
The final comparison validates the candidate independently of the iteration. -/
private def guess (n : ℕ) : ℕ → ℕ
  | 0 => 100000
  | k+1 => let x := guess n k; (x+n/x)/2

private def upperSqrt (n : ℕ) : ℕ :=
  let x := guess n 15 + 1
  if n < x^2 then x else Nat.sqrt n + 1

private theorem upperSqrt_spec (n : ℕ) : n < (upperSqrt n)^2 := by
  unfold upperSqrt
  dsimp only
  split
  · assumption
  · exact Nat.lt_succ_sqrt' _

/-- Upper bound on the coefficient divided by t in units of 10⁻⁵.
    The input ratio a/b bounds t, and k is a lower bound for m. -/
private def price (k a b j : ℕ) : ℕ :=
  upperSqrt (100000^2*(j-1)^j*a^(j-2) / ((k-1)^j*b^(j-2)))

private def total (k a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total k a b n + if 3 ≤ n+1 then price k a b (n+1) else 0

private theorem price_sq (k a b j : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (hj : 3 ≤ j) :
    (((j:ℝ)-1)/((k:ℝ)-1))^j * ((a:ℝ)/b)^(j-2) ≤ ((price k a b j:ℝ)/100000)^2 := by
  have ha := upperSqrt_spec (100000^2*(j-1)^j*a^(j-2) / ((k-1)^j*b^(j-2)))
  have hk' : 0 < k-1 := by omega
  have hn : 100000^2*(j-1)^j*a^(j-2) ≤ (price k a b j)^2 * ((k-1)^j*b^(j-2)) :=
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (k-1)^j*b^(j-2))).mp ha).le
  have hn' : (100000:ℝ)^2*(↑(j-1) : ℝ)^j*(a:ℝ)^(j-2) ≤
      (price k a b j:ℝ)^2 * ((↑(k-1) : ℝ)^j*(b:ℝ)^(j-2)) := by exact_mod_cast hn
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one] at hn'
  have kp : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hn']

private theorem price_le {k a b j : ℕ} (hk : 2 ≤ k) (hb : 0 < b)
    (hj : 3 ≤ j) (hm : k ≤ m) {t v : ℝ} (ht : 0 ≤ t) (hu : t ≤ (a:ℝ)/b)
    (hv : v^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j) :
    v ≤ price k a b j / 100000 * t := by
  have jk : 3 ≤ (j:ℝ) := by exact_mod_cast hj
  have kl : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : (k:ℝ) ≤ m := by exact_mod_cast hm
  have he : (((j:ℝ)-1)/((m:ℝ)-1))^j * t^(j-2) ≤ ((price k a b j:ℝ)/100000)^2 := by
    refine le_trans ?_ (price_sq k a b j hk hb hj)
    have h₁ : 0 ≤ ((j:ℝ)-1)/((m:ℝ)-1) := div_nonneg (by linarith) (by linarith)
    apply mul_le_mul _ (pow_le_pow_left₀ ht hu _) (by positivity) _
    · exact pow_le_pow_left₀ h₁ (div_le_div_of_nonneg_left (by linarith)
        (by linarith) (by linarith)) _
    · exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  apply le_of_sq_le_sq _ (by positivity)
  apply hv.trans
  have hg : t^j = t^(j-2)*t^2 := by rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ j by omega)]
  rw [mul_pow, mul_pow, hg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg t)

private theorem total_le {k a b n : ℕ} (hk : 2 ≤ k) (hb : 0 < b)
    (hm : k ≤ m) (hn : n ≤ m) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (a:ℝ)/b)
    {f : ℕ → ℝ} (hf : ∀ j, 3 ≤ j → j ≤ m → (f j)^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j) :
    ∑ j ∈ Icc 3 n, f j ≤ total k a b n / 100000 * t := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    by_cases h : 3 ≤ n+1
    · have he : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
        ext j
        simp only [mem_insert, mem_Icc]
        omega
      rw [he, sum_insert (by simp), if_pos h, Nat.cast_add, add_div, add_mul, add_comm]
      exact add_le_add (ih (by omega)) (price_le hk hb h hm ht hu (hf _ h hn))
    · rw [if_neg h, add_zero]
      have he : Icc 3 (n+1) = Icc 3 n := by ext j; simp only [mem_Icc]; omega
      rw [he]
      exact ih (by omega)

set_option maxHeartbeats 1000000 in
private theorem cert (hm : 6 ≤ m) (hm' : m ≤ 10) :
    total m 19 81 m ≤ 34300 ∧
    total m 19 81 m * (m-1) ≤ 14500*(m-1)+100000 ∧
    total m (38*m-100) (162*m) m * (38*m-100) ≤ 2500*(162*m) := by
  interval_cases m <;> decide +kernel

private theorem cert11 : total 11 19 81 11 ≤ 9600 := by decide +kernel


private theorem large_sum {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19/81)
    (hm : 11 ≤ m) {f : ℕ → ℝ}
    (hf : ∀ j, 3 ≤ j → j ≤ m → (f j)^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j) :
    ∑ j ∈ Icc 3 m, f j ≤ 1/10 * t := by
  have he : (∑ j ∈ Icc 3 11, f j) ≤ 96/1000 * t := by
    have hs := total_le (k := 11) (a := 19) (b := 81) (n := 11)
      (by decide) (by decide) hm hm ht (by norm_num; exact hu) hf
    have hc : (total 11 19 81 11 : ℝ) ≤ 9600 := by exact_mod_cast cert11
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  have hh (n : ℕ) (hn : 11 ≤ n) (hn' : n ≤ m) :
      (∑ j ∈ Icc 3 n, f j) + 2*(1/2)^(n-1)*t ≤ 1/10*t := by
    induction n, hn using Nat.le_induction with
    | base => norm_num; linarith
    | succ n hn ih =>
      have h₁ : (n:ℝ)+1 ≤ m := by exact_mod_cast hn'
      have h₂ : 11 ≤ (n:ℝ) := by exact_mod_cast hn
      have h₃ : f (n+1) ≤ (1/2)^(n-1) * t := by
        apply le_of_sq_le_sq _ (by positivity)
        refine (hf (n+1) (by omega) hn').trans ?_
        rw [Nat.cast_succ, add_sub_cancel_right]
        have hd : (n:ℝ)/((m:ℝ)-1) ≤ 1 := by
          rw [div_le_iff₀ (by linarith : 0 < (m:ℝ)-1)]
          linarith
        have ha : 0 ≤ (n:ℝ)/((m:ℝ)-1) := div_nonneg (by positivity) (by linarith)
        refine (pow_le_pow_left₀ (mul_nonneg ha ht) (mul_le_of_le_one_left ht hd) (n+1)).trans ?_
        rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
        have hj : t^(n+1) = t^(n-1)*t^2 := by rw [← pow_add, show n-1+2 = n+1 by omega]
        rw [hj]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (by linarith) _) (sq_nonneg _)
      have hr : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
        ext j
        simp only [mem_insert, mem_Icc]
        omega
      rw [hr, sum_insert (by simp), show n+1-1 = n-1+1 by omega, pow_succ]
      linarith only [ih (by omega), h₃]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hh m hm le_rfl)

private theorem small_sum {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19/81)
    (hm : 6 ≤ m) (hm' : m ≤ 10) {f : ℕ → ℝ}
    (hf : ∀ j, 3 ≤ j → j ≤ m → (f j)^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j) :
    ∑ j ∈ Icc 3 m, f j ≤ 343/1000*t ∧
    ∑ j ∈ Icc 3 m, f j ≤ (145/1000+1/((m:ℝ)-1))*t ∧
    (t ≤ (1 - 1/(2*(m:ℝ)))/(81/100)-1 → ∑ j ∈ Icc 3 m, f j ≤ 25/1000) := by
  have h : 6 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : 2 ≤ m := by omega
  obtain ⟨h₁,h₂,h₃⟩ := cert hm hm'
  have he : (total m 19 81 m : ℝ) ≤ 34300 := by exact_mod_cast h₁
  have hq : (total m 19 81 m : ℝ)*((↑(m-1)):ℝ) ≤ 14500*(↑(m-1):ℝ)+100000 := by
    exact_mod_cast h₂
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hq
  have hs := total_le (k := m) (a := 19) (b := 81) (n := m) hc (by decide) le_rfl le_rfl
    ht (by norm_num; exact hu) hf
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right (by linarith) ht),
    hs.trans (mul_le_mul_of_nonneg_right ?_ ht), ?_⟩
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < (m:ℝ)-1)]
    linarith only [hq]
  intro hT
  have hb : 0 < 162*m := by omega
  have ha : t ≤ (↑(38*m-100):ℝ)/(↑(162*m):ℝ) := by
    rw [Nat.cast_sub (by omega : 100 ≤ 38*m)]
    push_cast
    apply hT.trans_eq
    have hm0 : (m:ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hs' := total_le hc hb le_rfl le_rfl ht ha hf
  have hi : (total m (38*m-100) (162*m) m:ℝ) * (↑(38*m-100):ℝ) ≤ 2500 * (↑(162*m):ℝ) := by
    exact_mod_cast h₃
  refine hs'.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hi]

/-- The first two estimates use only the bound 19/81. The last
estimate uses the smaller variance forced by Xi at least 1/2. -/
theorem tail_bounds (hm : 6 ≤ m) (ε : Fin m → ℂ) (hz : ∑ i, ε i = 0)
    {t : ℝ} (ht : (∑ i, ‖ε i‖^2) ≤ (m:ℝ)*t) (ht' : t ≤ 19/81) :
    tail ε ≤ 343/1000*t ∧ tail ε ≤ (145/1000+1/((m:ℝ)-1))*t ∧
    (t ≤ (1 - 1/(2*(m:ℝ)))/(81/100)-1 → tail ε ≤ 25/1000) := by
  have h : 6 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht₀ : 0 ≤ t := nonneg_of_mul_nonneg_right
    ((show 0 ≤ ∑ i, ‖ε i‖^2 by positivity).trans ht) (by linarith : 0 < (m:ℝ))
  let f := fun j => ‖(∏ i, (1+X*C (ε i))).coeff j / (m.choose j : ℂ)‖
  have hf : ∀ j, 3 ≤ j → j ≤ m → (f j)^2 ≤ ((((j:ℝ)-1)/((m:ℝ)-1))*t)^j :=
    fun _ hj hj' => schoenberg_coeff (by omega) hj' (by omega) ε hz ht
  by_cases hm' : m ≤ 10
  · exact small_sum ht₀ ht' hm hm' hf
  have hh : tail ε ≤ 1/10*t := large_sum ht₀ ht' (by omega) hf
  refine ⟨by linarith, hh.trans (mul_le_mul_of_nonneg_right ?_ ht₀), fun _ => by linarith⟩
  linarith [one_div_pos.mpr (by linarith : 0 < (m:ℝ)-1)]

end
end Borcea.TailCoeff
