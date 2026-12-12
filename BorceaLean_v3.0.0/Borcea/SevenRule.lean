import Borcea.SevenMoments
import Borcea.SevenMovement
import Borcea.CentralEndpoint

/-! # Exclusion by a signed quadrature certificate

The certificate bounds the integral to the nominal endpoint, pays for
the change in endpoint, and compares with the polynomial value there.
-/
namespace Borcea.Seven
open Central Central.Box

private theorem comparison {E m n l p : ℕ} (h : E+(m+1)*(n+l) < (m+1)*p) :
    val E < ((m:ℝ)+1)*(val p-val n + -val l) := by
  have hr := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at hr
  unfold val
  linarith only [hr]

theorem Region.contra {m : ℕ} {d : Region} {r : Residual m} (hd : d.Fits r)
    {e : Ep} {u : Node} {ts : List Sample} (h : d.check e u ts = true) : False := by
  simp only [Region.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hz⟩,hu⟩,ht⟩,hn⟩ := h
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
  have hq := total_bound hd s ht
  have hc : Continuous (d.proj r) :=
    Complex.continuous_re.comp (continuous_const.mul (endpointF_continuous9 r.a r.w))
  have hi := add_le_add hq hm
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hi
  rw [hd.M] at hn
  exact r.exclude_projection hz' (d.angle r)
    ((ep_bound_of hd.encloses hd.i he).trans_lt ((comparison hn).trans_le
      (mul_le_mul_of_nonneg_left hi (by positivity))))

end Borcea.Seven
