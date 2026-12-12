import Borcea.FastMoveCode
import Borcea.WeightedRule
import Borcea.SharpMovement

/-! For an endpoint at 0.35 we can estimate the entire short interval
by an exponential. Keep whichever of the two movement estimates costs less. -/
namespace Borcea.Seven.FastMove
open Central Central.Box Set MeasureTheory
open Precise (stretch)

variable {m : ℕ} {d : Region} {r : Residual m}

private theorem val_mono {a b : ℕ} (hab : a ≤ b) : val a ≤ val b := by
  unfold val
  gcongr

private theorem intervals {a : ℕ} {x y : ℝ} (ha : 14000000000 ≤ a)
    (hx : val a - 35/100 ≤ x) (hy : y ≤ 35/100 + val (width a)) :
    (105/100 ≤ x ∧ y ≤ 40/100 ∧ (rate a:ℝ)/100 = 55/100) ∨
    (125/100 ≤ x ∧ y ≤ 45/100 ∧ (rate a:ℝ)/100 = 70/100) ∨
    (165/100 ≤ x ∧ y ≤ 55/100 ∧ (rate a:ℝ)/100 = 80/100) := by
  by_cases h : 20000000000 ≤ a
  · right; right
    have h₀ := val_mono h
    rw [width,if_pos h] at hy
    rw [rate,if_pos h]
    norm_num [val] at h₀ hx hy ⊢
    constructor <;> linarith
  rw [width,if_neg h] at hy
  rw [rate,if_neg h]
  by_cases h' : 16000000000 ≤ a
  · right; left
    have h₀ := val_mono h'
    rw [if_pos h'] at hy ⊢
    norm_num [val] at h₀ hx hy ⊢
    constructor <;> linarith
  left
  have h₀ := val_mono ha
  rw [if_neg h'] at hy ⊢
  norm_num [val] at h₀ hx hy ⊢
  constructor <;> linarith

private theorem exp_rate (m k : ℕ) :
    Real.exp (-(m:ℝ)*((k:ℝ)/100)*(35/100)) ≤ val (expUp 0 (m*k*35000000)) := by
  rw [neg_mul,neg_mul]
  apply negExp_bound
  push_cast
  exact le_of_eq (by ring)

private theorem mul_up (x y : ℕ) : val x * val y ≤ val (x*y/S+1) := by
  refine le_trans ?_ (vquo _ _ (by decide : 0 < S))
  unfold val S
  push_cast
  exact le_of_eq (by ring)

theorem move (hd : d.Fits r) {s : ℕ} {b : ℝ} (hs : val s ≤ b) (hb : b ≤ r.a)
    (ht : b ≤ val s+val (d.b-d.a)) (he : r.a-b = val d.a-val s)
    (u : Node) (hx : val u.X ≤ r.a)
    (hu : ‖endpointF9 r.a r.w (val u.X)‖ ≤ val (u.M d)) :
    -val (loss d s u) ≤ ∫ x in (val s)..b, d.proj r x := by
  have base := Region.move hd hs hb ht u hx hu
  simp only [loss]
  split
  next h =>
    obtain ⟨ha,hz,hw⟩ := h
    rw [vmin,neg_le]
    refine le_min (by rwa [← neg_le]) ?_
    have h₀ : r.a-b = 35/100 := by
      have hsub : val (d.a-s) = val d.a-val s := by
        unfold val
        rw [Nat.cast_sub (by omega : s ≤ d.a),sub_div]
      rw [he,← hsub,hz]
      norm_num [val]
    let E := expUp 0 (d.M*rate d.a*35000000)
    have hf (x : ℝ) (h : x ∈ Icc (val s) b) : -val E ≤ d.proj r x := by
      have hl : 35/100 ≤ r.a-x := by linarith only [h.2,h₀]
      have hx' : val d.a-35/100 ≤ x := by linarith only [h.1,h₀,he]
      have hy : r.a-x ≤ 35/100 + val (width d.a) := by
        linarith only [h.1,h₀,ht,val_mono hw]
      have hprod := primitive_sharp_bound r.closed r.sum_norm hl (intervals ha hx' hy)
      have hr : ‖endpointF9 r.a r.w x‖ ≤ val E := by
        unfold E
        rw [hd.M]
        exact hprod.trans (exp_rate _ _)
      apply (abs_le.mp _).1
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hr
    have hc : Continuous (d.proj r) :=
      Complex.continuous_re.comp (continuous_const.mul (endpointF_continuous9 r.a r.w))
    have hi := intervalIntegral.integral_mono_on (μ := volume)
      hs intervalIntegrable_const (hc.intervalIntegrable _ _) hf
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    refine le_trans ?_ (mul_up _ E)
    linarith only [hi,mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ht) (vnonneg E)]
  next => exact base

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
    (hn : stretch*d.toBox.ep e d.i+(d.M+1)*(w.n+stretch*loss d (d.a-e.z) u) <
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
  have hm := move hd hs hb htop (by linarith only [hseq]) u hx hM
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
  exact contra_of hd (w:=Weighted.total d (d.a-e.z) ts) he hz hu (Weighted.total_bound hd _ ht) hn

end Borcea.Seven.FastMove
