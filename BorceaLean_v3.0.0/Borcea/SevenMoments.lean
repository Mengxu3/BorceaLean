import Borcea.SevenRuleCode
import Borcea.SevenSample
import Borcea.SevenExpansion
import Borcea.SevenCoeff
import Borcea.CentralRadialRound

/-! # The signed quadrature inequality

Every sample can have either sign. Its weight contributes to an exact
moment subtraction, so no interpolation accuracy hypothesis is needed. -/
namespace Borcea.Seven
open Central Central.Box

variable {m : ℕ} {r : Residual m} {d : Region}

noncomputable def Bal.raw (w : Bal) : ℝ := (w.p:ℝ)-w.n
noncomputable def Bal.value (w : Bal) : ℝ := val w.p-val w.n

theorem Bal.value_eq (w : Bal) : w.value = w.raw/10000000000 := by
  rw [value,raw,sub_div]

theorem Bal.plus_value (x y : Bal) : (x.plus y).value = x.value+y.value := by
  simp only [value,plus,vadd]
  ring

theorem Bal.pay_bound (w : Bal) {D L H O : ℕ} {z : ℝ} (hD : 0 < D)
    (hl : val L - val O ≤ z) (hu : z ≤ val H - val O) :
    (w.pay D L H O).value ≤ w.raw/D*z := by
  let a := w.p-w.n
  let b := w.n-w.p
  have he : w.raw = (a:ℝ)-b := by
    unfold raw
    rcases le_total w.p w.n with h|h
    · unfold a b
      rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      ring
    unfold a b
    rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    ring
  have hn := sub_le_sub (rad_floor (a*L+b*O) D hD) (vquo (b*H+a*O) D hD)
  refine hn.trans ?_
  rw [he]
  push_cast
  rw [div_right_comm,div_right_comm _ (D:ℝ),← sub_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold val at hl hu
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b)]

theorem Sample.bound (hd : d.Fits r) (t : Sample) (hx : t.x.X ≤ d.a) :
    (t.pay d).value ≤ t.w.value*d.proj r (val t.x.X) := by
  obtain ⟨_,_,hl,hu⟩ := Node.bounds hd hx
  rw [Bal.value_eq t.w, show (10000000000:ℝ) = (S:ℝ) by norm_num [S]]
  refine Bal.pay_bound _ (by decide : 0 < S) ?_ ?_
  · simpa only [show val S = 1 by norm_num [val,S]] using hl
  · rw [vadd,add_sub_cancel_right]
    exact hu

private theorem fact (m : ℕ) : factorial m = m.factorial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [factorial, Nat.factorial_succ,ih]

theorem binom_eq {k m : ℕ} (hk : k ≤ m) : binom m k = m.choose k := by
  simp only [binom,fact]
  exact (Nat.choose_eq_factorial_div_factorial hk).symm

theorem coef_bound (hd : d.Fits r) (s k : ℕ) (ts : List Sample) (hk : k ≤ m) :
    (coefPay d s k ts).value ≤
      (resid s k ts).raw/(((k+1)*S^(k+1):ℕ):ℝ)*d.coeff r k := by
  have hD : 0 < (k+1)*S^(k+1) := by
    have : 0 < S := by decide
    positivity
  simp only [coefPay]
  split_ifs with h
  · have hb := Region.coeff_bounds hd h
    have hs : val (1000*S) = 1000 := by norm_num [val,S]
    exact Bal.pay_bound _ hD (by rw [hs]; exact hb.1) (by rw [hs]; exact hb.2)
  · have hb := abs_le.mp (d.coeff_abs r k)
    rw [hd.M,binom_eq hk]
    apply Bal.pay_bound _ hD
    · simpa [val,S] using hb.1
    · rw [show 2*(m.choose k*S) = m.choose k*S+m.choose k*S by omega,vadd,add_sub_cancel_right]
      simpa [val,S] using hb.2

theorem resid_eq (s k : ℕ) (ts : List Sample) :
    (resid s k ts).raw / (((k+1)*S^(k+1):ℕ):ℝ) =
      (val s)^(k+1)/((k:ℝ)+1) - (moments k ts).raw / 10000000000^(k+1) := by
  simp only [resid,Bal.raw,Bal.mul,S,val]
  push_cast
  rw [div_pow]
  field_simp
  ring

private theorem split_moment (k : ℕ) (t : Sample) (ts : List Sample) :
    (moments k (t :: ts)).raw / 10000000000^(k+1) =
      (val t.x.X)^k*t.w.value + (moments k ts).raw / 10000000000^(k+1) := by
  simp only [moments,Bal.raw,Bal.value,Bal.mul,Bal.plus,val]
  push_cast
  rw [div_pow,pow_succ]
  ring

private theorem samples_bound (hd : d.Fits r) (ts : List Sample)
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    (samples d ts).value ≤ ∑ k ∈ Finset.range (m+1),
      d.coeff r k*((moments k ts).raw / 10000000000^(k+1)) := by
  induction ts with
  | nil => simp [samples,moments,Bal.value,Bal.raw,val]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    simp_rw [split_moment,mul_add]
    rw [Finset.sum_add_distrib,samples,Bal.plus_value]
    refine add_le_add ((Sample.bound hd t (of_decide_eq_true ht.1)).trans_eq ?_) (ih ht.2)
    rw [Region.expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem charges_bound (hd : d.Fits r) (s : ℕ) (ts : List Sample) (n : ℕ)
    (hn : n ≤ m+1) :
    (charges d s ts n).value ≤ ∑ k ∈ Finset.range n, d.coeff r k*
      ((val s)^(k+1)/((k:ℝ)+1)-(moments k ts).raw / 10000000000^(k+1)) := by
  induction n with
  | zero => simp [charges,Bal.value,val]
  | succ n ih =>
    rw [charges,Bal.plus_value,Finset.sum_range_succ]
    refine add_le_add (ih (by omega)) ((coef_bound hd s n ts (by omega)).trans_eq ?_)
    rw [resid_eq,mul_comm]

theorem total_bound (hd : d.Fits r) (s : ℕ) {ts : List Sample}
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    val (total d s ts).p - val (total d s ts).n ≤
      ∫ x in (0:ℝ)..(val s), d.proj r x := by
  change (total d s ts).value ≤ _
  rw [total,Bal.plus_value,hd.M,Region.integral]
  refine (add_le_add (samples_bound hd ts ht) (charges_bound hd s ts (m+1) le_rfl)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Borcea.Seven
