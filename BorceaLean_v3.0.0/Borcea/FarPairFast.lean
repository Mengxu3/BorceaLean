import Borcea.FarPairRational

namespace Borcea.Far.Fast
open Finset

def binom (n j : ℕ) : ℕ := n.factorial / (j.factorial * (n-j).factorial)

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, ih, sum_range_succ]

theorem binom_eq {n j : ℕ} (hj : j ≤ n) : binom n j = n.choose j := by
  rw [binom,Nat.choose_eq_factorial_div_factorial hj]

def momentDen (h : ℕ) := h^(h-2) * h.factorial

def intC (h r : ℕ) :=
  h^(h-2-r) * sumN (fun l =>
    binom r l * (h-2)^(r-l) * 2^l * 2 * (h.factorial / (l+2))) (r+1)

def intE (h r : ℕ) :=
  h^(h-2-r) * 2 * (h-2)^r * (h.factorial / ((r+1)*(r+2)))

def row (m k i r : ℕ) :=
  binom k i * (2+i+r).factorial * (m-(2+i+r)).factorial

def scaledPower (n j a b : ℕ) := a^j * b^(n-j)

def total (m k h A B D E : ℕ) (J : ℕ → ℕ → ℕ) : ℕ :=
  sumN (fun r => binom (h-2) r * J h r * scaledPower (h-2) r D E *
    sumN (fun i => row m k i r * scaledPower k i A B) (k+1)) (h-2+1)

def denominator (m k h B E : ℕ) := m.factorial * momentDen h * B^k * E^(h-2)

variable {m k h i j r l : ℕ}

private theorem factorial_ratio {d n : ℕ} (hd : d ∣ n.factorial) (hp : 0 < d) :
    ((n.factorial / d : ℕ):ℚ) = (n.factorial:ℚ)/d := by
  rw [eq_div_iff (by positivity : (d:ℚ) ≠ 0)]
  exact_mod_cast Nat.div_mul_cancel hd

private theorem scale {a b n : ℕ} (hj : j ≤ n) (hb : 0 < b) :
    (scaledPower n j a b : ℚ) = ((a:ℚ)/b)^j * (b:ℚ)^n := by
  unfold scaledPower
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow,div_mul_eq_mul_div,
    eq_div_iff (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel hj]

private theorem c_powers (hh : 3 ≤ h) (hr : r ≤ h-2) (hl : l ≤ r) :
    (↑(h^(h-2-r) * ((h-2)^(r-l) * 2^l)) : ℚ) =
      (((h:ℚ)-2)/h)^(r-l)*(1-((h:ℚ)-2)/h)^l*(h:ℚ)^(h-2) := by
  have hn : 0 < h := by omega
  have he : 1-((h:ℚ)-2)/h = 2/(h:ℚ) := by field_simp; ring
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub (by omega : 2 ≤ h),Nat.cast_ofNat,
    div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hl,
    div_mul_eq_mul_div,eq_div_iff (by positivity)]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hr,mul_comm]

private theorem c_piece (hh : 3 ≤ h) (hr : r ≤ h-2) (hl : l ≤ r) :
    (↑(h^(h-2-r)*(binom r l*(h-2)^(r-l)*2^l*2*(h.factorial/(l+2)))) : ℚ) =
      ((r.choose l:ℚ)*(((h:ℚ)-2)/h)^(r-l)*(1-((h:ℚ)-2)/h)^l*(2/(l+2:ℚ))) *
      (momentDen h:ℚ) := by
  have hd := Nat.dvd_factorial (by omega : 0 < l+2) (show l+2 ≤ h by omega)
  have he := c_powers hh hr hl
  rw [binom_eq hl, show h^(h-2-r)*(r.choose l*(h-2)^(r-l)*2^l*2*(h.factorial/(l+2))) =
    h^(h-2-r)*((h-2)^(r-l)*2^l)*r.choose l*2*(h.factorial/(l+2)) by ring]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,he,factorial_ratio hd (by omega),momentDen]
  push_cast
  ring

theorem intC_eq (hh : 3 ≤ h) (hr : r ≤ h-2) :
    (intC h r : ℚ) = cMomentQ h r * (momentDen h:ℚ) := by
  rw [intC,sumN_eq,mul_sum,Nat.cast_sum]
  unfold cMomentQ
  rw [sum_mul]
  exact sum_congr rfl (fun l hl => c_piece hh hr (Nat.le_of_lt_succ (mem_range.mp hl)))

theorem intE_eq (hh : 3 ≤ h) (hr : r ≤ h-2) :
    (intE h r : ℚ) = eMomentQ h r * (momentDen h:ℚ) := by
  have hd : (r+1)*(r+2) ∣ h.factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (show r+2 ≤ h by omega))
    rw [Nat.factorial_succ,Nat.factorial_succ]
    exact ⟨r.factorial,by ring⟩
  have he := scale (a := h-2) hr (by omega : 0 < h)
  unfold scaledPower at he
  rw [Nat.cast_sub (by omega : 2 ≤ h),Nat.cast_ofNat] at he
  unfold intE eMomentQ momentDen
  rw [show h^(h-2-r)*2*(h-2)^r = 2*((h-2)^r*h^(h-2-r)) by ring]
  rw [Nat.cast_mul,Nat.cast_mul,he,factorial_ratio hd (by positivity)]
  push_cast
  ring

private theorem row_eq (hs : k+h=m) (hh : 3 ≤ h) (hi : i ≤ k) (hr : r ≤ h-2) :
    (row m k i r:ℚ) = (k.choose i : ℚ) / (m.choose (2+i+r):ℚ) * (m.factorial:ℚ) := by
  have hj : 2+i+r ≤ m := by omega
  have hpos : (m.choose (2+i+r):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have he : (m.choose (2+i+r):ℚ)*(2+i+r).factorial*(m-(2+i+r)).factorial = (m.factorial:ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold row
  rw [binom_eq hi, Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div,eq_div_iff hpos, ← he]
  ring


private theorem split_rat {w : ℚ} (hw : 0 ≤ w) : (w.num.toNat:ℚ)/w.den = w := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hw), Rat.num_div_den]

def fastEnd (m k h : ℕ) (W ω : ℚ) (J : ℕ → ℕ → ℕ) : ℚ :=
  let z := ω/((h:ℚ)-2)
  (total m k h W.num.toNat W.den z.num.toNat z.den J : ℚ) /
    (denominator m k h W.den z.den : ℚ)

set_option maxHeartbeats 600000 in
theorem fastEnd_eq (hs : k+h=m) (hh : 3 ≤ h) {W ω : ℚ} (hw : 0 ≤ W) (ho : 0 ≤ ω)
    {J : ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℚ}
    (hf : ∀ r, r ≤ h-2 → (J h r:ℚ) = f h r * (momentDen h:ℚ)) :
    fastEnd m k h W ω J = endpointQ m k h W ω f := by
  let z := ω/((h:ℚ)-2)
  have hh' : 3 ≤ (h:ℚ) := by exact_mod_cast hh
  have hz : 0 ≤ z := div_nonneg ho (by linarith)
  have hn : denominator m k h W.den z.den ≠ 0 := by
    have hp : 0 < h := by omega
    unfold denominator momentDen
    have := W.den_pos
    have := z.den_pos
    have := Nat.factorial_pos m
    have := Nat.factorial_pos h
    positivity
  change (_:ℚ)/(denominator m k h W.den z.den:ℚ) = _
  rw [div_eq_iff (by exact_mod_cast hn : (denominator m k h W.den z.den:ℚ) ≠ 0)]
  unfold total endpointQ
  rw [sumN_eq,Nat.cast_sum,sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [sumN_eq,Finset.mul_sum,Nat.cast_sum,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,binom_eq hr',hf r hr',
    scale hr' z.den_pos,split_rat hz,row_eq hs hh hi' hr',
    scale hi' W.den_pos,split_rat hw]
  unfold denominator
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  unfold z
  ring

end Borcea.Far.Fast

namespace Borcea.Far

def clippedFastQ (m k h : ℕ) (W ω Vmax : ℚ) :=
  clipQ h ω Vmax (Fast.fastEnd m k h W ω Fast.intC) (Fast.fastEnd m k h W ω Fast.intE)

theorem clippedFastQ_eq {m k h : ℕ} (hs : k+h=m) (hh : 3 ≤ h)
    {W ω : ℚ} (hw : 0 ≤ W) (ho : 0 ≤ ω) (Vmax : ℚ) :
    clippedFastQ m k h W ω Vmax = clippedQ m k h W ω Vmax := by
  unfold clippedFastQ clippedQ
  rw [Fast.fastEnd_eq hs hh hw ho (f := cMomentQ) (fun _ hr => Fast.intC_eq hh hr),
    Fast.fastEnd_eq hs hh hw ho (f := eMomentQ) (fun _ hr => Fast.intE_eq hh hr)]

theorem FiniteSplit.interpolation_fast {m k h : ℕ} (d : FiniteSplit m k h)
    {W ω Vmax : ℚ} (hW : d.W ≤ (W:ℝ)) (hw : d.ω ≤ (ω:ℝ)) (hV : d.V ≤ (Vmax:ℝ)) :
    ‖d.Z-d.Z0‖ ≤ (clippedFastQ m k h W ω Vmax : ℝ) := by
  have ha : 0 ≤ W := by exact_mod_cast d.W_nonneg.trans hW
  have hb : 0 ≤ ω := by exact_mod_cast (le_trans (by positivity : 0 ≤ ∑ i, ‖d.x i‖) (d.sum_x.trans hw))
  rw [clippedFastQ_eq d.size d.h_three ha hb]
  exact d.interpolation_rational hW hw hV

end Borcea.Far
