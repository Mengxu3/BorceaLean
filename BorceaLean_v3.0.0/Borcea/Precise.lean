import Borcea.PreciseCode
import Borcea.SevenRule

/-! # Exact homogeneity of the quadrature inequality -/
namespace Borcea.Seven.Precise
open Central Central.Box
variable {m : ℕ} {r : Residual m} {d : Region}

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
      (stretch:ℝ)*(val s)^(k+1)/((k:ℝ)+1) - (moments k ts).raw / 10000000000^(k+1) := by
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

private theorem samples_bound (score : List Sample → Bal) (hz : (score []).value ≤ 0)
    (hs : ∀ (t : Sample) (ts : List Sample), t.x.X ≤ d.a →
      (score (t :: ts)).value ≤ t.w.value*d.proj r (val t.x.X) + (score ts).value)
    (ts : List Sample)
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    (score ts).value ≤ ∑ k ∈ Finset.range (m+1),
      d.coeff r k*((moments k ts).raw / 10000000000^(k+1)) := by
  induction ts with
  | nil => simpa [moments,Bal.raw] using hz
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    simp_rw [split_moment,mul_add]
    rw [Finset.sum_add_distrib]
    refine (hs t ts (of_decide_eq_true ht.1)).trans (add_le_add (le_of_eq ?_) (ih ht.2))
    rw [Region.expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem charges_bound (hd : d.Fits r) (s : ℕ) (ts : List Sample) (n : ℕ)
    (hn : n ≤ m+1) :
    (charges d s ts n).value ≤ ∑ k ∈ Finset.range n, d.coeff r k*
      ((stretch:ℝ)*(val s)^(k+1)/((k:ℝ)+1)-(moments k ts).raw / 10000000000^(k+1)) := by
  induction n with
  | zero => simp [charges,Bal.value,val]
  | succ n ih =>
    rw [charges,Bal.plus_value,Finset.sum_range_succ]
    refine add_le_add (ih (by omega)) ((coef_bound hd s n ts (by omega)).trans_eq ?_)
    rw [resid_eq,mul_comm]

/-- Every pointwise sample bound can be used with the same moment corrections. -/
theorem total_bound_of (hd : d.Fits r) (score : List Sample → Bal)
    (hz : (score []).value ≤ 0)
    (hs : ∀ (t : Sample) (ts : List Sample), t.x.X ≤ d.a →
      (score (t :: ts)).value ≤ t.w.value*d.proj r (val t.x.X) + (score ts).value)
    (s : ℕ) {ts : List Sample}
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    ((score ts).plus (charges d s ts (d.M+1))).value ≤
      (stretch:ℝ)*(∫ x in (0:ℝ)..(val s), d.proj r x) := by
  rw [Bal.plus_value,hd.M,Region.integral,Finset.mul_sum]
  refine (add_le_add (samples_bound score hz hs ts ht)
    (charges_bound hd s ts (m+1) le_rfl)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem total_bound (hd : d.Fits r) (s : ℕ) {ts : List Sample}
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    val (total d s ts).p - val (total d s ts).n ≤
      (stretch:ℝ)*(∫ x in (0:ℝ)..(val s), d.proj r x) := by
  refine total_bound_of hd (samples d) (by simp [samples,Bal.value]) ?_ s ht
  intro t ts hx
  rw [samples,Bal.plus_value]
  exact add_le_add (Sample.bound hd t hx) le_rfl

private theorem comparison {E m n l p : ℕ} (h : stretch*E+(m+1)*(n+stretch*l) < (m+1)*p) :
    (stretch:ℝ)*val E < ((m:ℝ)+1)*(val p-val n + (stretch:ℝ)* -val l) := by
  have hr := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at hr
  unfold val
  linarith only [hr]

/-- A lower bound for the integral to the nominal endpoint is enough. -/
theorem contra_of (hd : d.Fits r) {e : Ep} {u : Node} {w : Bal}
    (he : d.toBox.epOK e d.i = true) (hz : e.z ≤ d.a) (hu : u.X ≤ d.a)
    (hq : val w.p - val w.n ≤
      (stretch:ℝ)*(∫ x in (0:ℝ)..(val (d.a-e.z)), d.proj r x))
    (hn : stretch*d.toBox.ep e d.i+(d.M+1)*(w.n+stretch*d.loss (d.a-e.z) u) <
      (d.M+1)*w.p) : False := by
  let s := d.a-e.z
  have hz' : val e.z ≤ r.a := le_trans (by unfold val; gcongr) hd.a
  have hseq : val s = val d.a-val e.z := by
    unfold s val
    rw [Nat.cast_sub hz,sub_div]
  have hs : val s ≤ r.a-val e.z := by rw [hseq]; exact sub_le_sub_right hd.a _
  have hb : r.a-val e.z ≤ r.a := sub_le_self _ (vnonneg _)
  have htop : r.a-val e.z ≤ val s + val (d.b-d.a) := by
    have hv : val d.b-val d.a ≤ val (d.b-d.a) := by
      unfold val
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_cast_upper _ _) (by norm_num)
    linarith only [hseq,hd.b,hv]
  obtain ⟨hx,hM,_⟩ := Node.bounds hd hu
  have hm := Region.move hd hs hb htop u hx hM
  have hc : Continuous (d.proj r) :=
    Complex.continuous_re.comp (continuous_const.mul (endpointF_continuous9 r.a r.w))
  have hp : 0 < (stretch:ℝ) := by norm_num [stretch]
  have hi := add_le_add hq (mul_le_mul_of_nonneg_left hm hp.le)
  rw [← mul_add] at hi
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hi
  rw [hd.M] at hn
  apply r.exclude_projection hz' (d.angle r)
  refine (ep_bound_of hd.encloses hd.i he).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_left_comm]
  exact (comparison hn).trans_le (mul_le_mul_of_nonneg_left hi (by positivity))

theorem contra {m : ℕ} {d : Region} {r : Residual m} (hd : d.Fits r)
    {e : Ep} {u : Node} {ts : List Sample} (h : check d e u ts = true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hz⟩,hu⟩,ht⟩,hn⟩ := h
  exact contra_of hd (w:=total d (d.a-e.z) ts) he hz hu (total_bound hd _ ht) hn

end Borcea.Seven.Precise
