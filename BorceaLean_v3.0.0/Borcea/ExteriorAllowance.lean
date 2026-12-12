import Borcea.Kernel

/-!
# The quadratic allowance on the unit circle

On the unit circle the direction of q-t differs from that of q.
Two estimates absorb this change into the slack of the kernel bound.
The proof uses only polynomial inequalities and positive denominators.
-/
namespace Borcea.Exterior
noncomputable section
variable {j t d b : ℝ}

private theorem last_polynomial (hj : j ≤ 1) :
    (1-j^2)*(4-j)^2 ≤ 3/2*(5/4-j)*(4-2*j)^2 := by
  have h : 0 ≤ 2*j^2 - 126*j/5+2837/50-1 := by linarith [sq_nonneg j]
  linarith only [mul_nonneg h (sq_nonneg (j-7/10)),sq_nonneg (j-808/1000)]

private theorem positive_ratio (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : 1-t*j ≤ d) :
    (d+1)/(d+1-t*j) ≤ (4-j)/(4-2*j) := by
  have htj := mul_le_mul_of_nonneg_right ht' hj
  have hden : 0 < d+1-t*j := by linarith
  rw [div_le_div_iff₀ hden (by linarith : 0 < 4-2*j)]
  linarith only [mul_le_mul_of_nonneg_left (show 2-j ≤ d+1-t*j by linarith) hj,
    mul_le_mul_of_nonneg_right htj (show 0 ≤ 4-2*j by linarith)]

private theorem ratio_three_halves (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : 1-t*j ≤ d) (hd2 : d^2 = 1-2*t*j+t^2) :
    (1-j^2)*((d+1)/(d+1-t*j))^2 ≤ 3/2*d^2 := by
  have htj := mul_le_mul_of_nonneg_right ht' hj
  have hden : 0 < d+1-t*j := by linarith
  have hp : 0 ≤ (d+1)/(d+1-t*j) := div_nonneg (by linarith) hden.le
  have hj2 : 0 ≤ 1-j^2 := by nlinarith
  have hh := positive_ratio hj hj' ht ht' hd
  rcases le_total j (1/2) with h | h
  · have hu : (d+1)/(d+1-t*j) ≤ 7/6 :=
      hh.trans (by rw [div_le_iff₀ (by linarith : 0 < 4-2*j)]; linarith)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hj2,hd2,
      sq_nonneg (t-j),hj2]
  · have hdlo : 5/4-j ≤ d^2 := by
      linarith only [hd2,mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 2*j-t-1/2 by linarith)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hh 2) hj2).trans ?_
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos (by linarith : 0 < 4-2*j) 2)]
    exact (last_polynomial hj').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdlo (by norm_num)) (sq_nonneg _))

private theorem coeff_neg (hj : j ≤ 0) (hb : 0 ≤ b) (hb' : b ≤ 6/5) :
    (1-j^2)/2*(1-b*j/2)^2 ≤ 3/4-b*j/4-b^2/16 := by
  have hb2 := pow_le_pow_left₀ hb hb' 2
  have hbj := mul_nonpos_of_nonneg_of_nonpos hb hj
  linarith only [hb2,mul_le_mul_of_nonpos_right hb' hj,
    mul_le_mul_of_nonneg_right hb2 (sq_nonneg j),mul_nonpos_of_nonpos_of_nonneg hbj (sq_nonneg j),
    sq_nonneg (b*j^2),sq_nonneg (8*j+15/4)]

private theorem coeff_small (hj : 0 ≤ j) (hj' : j ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 6/5) :
    3/5*(1-b*j/2)^2 ≤ 3/4-b*j/4-b^2/16 := by
  have hbj := mul_nonneg hb hj
  have hu := mul_le_of_le_one_right hb hj'
  linarith only [pow_le_pow_left₀ hb hb' 2, hbj,
    mul_le_mul_of_nonneg_right (hu.trans hb') hbj]

private theorem coeff_large (hj : 1/5 ≤ j) (hj' : j ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 6/5) :
    3/4*(1-b*j/2)^2 ≤ 3/4-b*j/4-b^2/16 := by
  have h : b*(1+3*j^2) ≤ 8*j := by
    refine (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 1+3*j^2)).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 182/25-18/5*j by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h hb]

theorem allowance_coeff (hj : -1 ≤ j) (hj' : j ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hd : 0 ≤ d) (hd2 : d^2 = 1-2*t*j+t^2) (hb : 0 ≤ b) (hb' : b ≤ 6/5) :
    ∃ c : ℝ, 0 ≤ c ∧ c*(1-b*j/2)^2 ≤ 3/4-b*j/4-b^2/16 ∧
      (1-j^2)*((d+1)/(d+1-t*j))^2 ≤ 2*c*d^2 := by
  have hj2 : 0 ≤ 1-j^2 := by nlinarith
  have hdlo : 1-t*j ≤ d := by
    apply le_of_sq_le_sq _ hd
    linarith only [hd2,mul_nonneg (sq_nonneg t) hj2]
  rcases le_total j 0 with hn | hp
  · refine ⟨(1-j^2)/2,by positivity,coeff_neg hn hb hb',?_⟩
    have htj := mul_nonpos_of_nonneg_of_nonpos ht hn
    have hu : (d+1)/(d+1-t*j) ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < d+1-t*j)]
      linarith
    have hl : 0 ≤ (d+1)/(d+1-t*j) := div_nonneg (by linarith) (by linarith)
    have h : ((d+1)/(d+1-t*j))^2 ≤ d^2 :=
      (pow_le_pow_left₀ hl hu 2).trans (by linarith [sq_nonneg t])
    linarith only [mul_le_mul_of_nonneg_left h hj2]
  rcases le_total j (1/5) with hs | hl
  · refine ⟨3/5,by norm_num,coeff_small hp hj' hb hb',?_⟩
    have hh := positive_ratio hp hj' ht ht' hdlo
    have hden : 0 < d+1-t*j := by linarith [mul_le_mul_of_nonneg_right ht' hp]
    have hr := div_nonneg (show 0 ≤ d+1 by linarith) hden.le
    have hu : (d+1)/(d+1-t*j) ≤ 19/18 :=
      hh.trans (by rw [div_le_iff₀ (by linarith : 0 < 4-2*j)]; linarith)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) hj2,
      hd2,sq_nonneg (t-j),hj2]
  · refine ⟨3/4,by norm_num,coeff_large hl hj' hb hb',?_⟩
    linarith only [ratio_three_halves hp hj' ht ht' hdlo hd2]

end
end Borcea.Exterior
