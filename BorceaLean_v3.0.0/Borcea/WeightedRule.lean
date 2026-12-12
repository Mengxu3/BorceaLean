import Borcea.WeightedCode
import Borcea.WeightedEnvelope
import Borcea.Precise

/-! The same signed quadrature rule with sharper sample bounds. -/
namespace Borcea.Seven.Weighted
open Central Central.Box
variable {m : ℕ} {r : Residual m} {d : Region}

private theorem pay_le (hd : d.Fits r) (t : Sample) (hx : t.x.X ≤ d.a) :
    (pay d t).value ≤ t.w.value*d.proj r (val t.x.X) := by
  obtain ⟨_,hn,_,hu⟩ := Node.bounds hd hx
  rw [Bal.value_eq t.w, show (10000000000:ℝ) = (S:ℝ) by norm_num [S]]
  refine Bal.pay_bound _ (by decide : 0 < S) ?_ ?_
  · rw [show val S = 1 by norm_num [val,S],t.x.val_X]
    rw [t.x.val_X] at hn
    exact loNode_bound hd hn (t.x.M_le d)
  · rw [vadd,add_sub_cancel_right]
    exact hu

theorem total_bound (hd : d.Fits r) (s : ℕ) {ts : List Sample}
    (ht : ts.all (fun t => decide (t.x.X ≤ d.a)) = true) :
    val (total d s ts).p - val (total d s ts).n ≤
      (Precise.stretch:ℝ)*(∫ x in (0:ℝ)..(val s), d.proj r x) := by
  refine Precise.total_bound_of hd (samples d) (by simp [samples,Bal.value]) ?_ s ht
  intro t ts hx
  rw [samples,Bal.plus_value]
  exact add_le_add (pay_le hd t hx) le_rfl

theorem contra {m : ℕ} {d : Region} {r : Residual m} (hd : d.Fits r)
    {e : Ep} {u : Node} {ts : List Sample} (h : check d e u ts = true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hz⟩,hu⟩,ht⟩,hn⟩ := h
  exact Precise.contra_of hd (w:=total d (d.a-e.z) ts) he hz hu (total_bound hd _ ht) hn

end Borcea.Seven.Weighted
