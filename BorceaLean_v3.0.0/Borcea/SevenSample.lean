import Borcea.SevenSampleCode
import Borcea.SevenNode
import Borcea.CentralPlaneBound

/-! # Bounds at the sampling nodes of a degree-seven comparison -/

namespace Borcea.Seven
open Central Central.Box
noncomputable section

variable {m : ℕ} {d : Region} {r : Residual m}

theorem Region.Fits.encloses (hd : d.Fits r) : d.toBox.Encloses r :=
  ⟨hd.a,hd.b,hd.l,hd.re,hd.M.le,hd.N.ge⟩

theorem Node.val_X (u : Node) : val u.X = (u.j:ℝ)/100 := by
  unfold val X
  push_cast
  ring

theorem Node.M_le (u : Node) (d : Region) : u.M d ≤ S := by
  cases u
  · exact le_rfl
  · exact min_le_left _ _

private theorem node_norm (hd : d.Fits r) (u : Node) (hx : val u.X ≤ r.a) :
    ‖endpointF9 r.a r.w (val u.X)‖ ≤ val (u.M d) := by
  have h := primitive_segment_norm r.positive_degree r.pos r.closed r.sum_norm (vnonneg _) hx
  have hS : val S = 1 := by norm_num [val,S]
  cases u with
  | unit j => exact h.trans_eq hS.symm
  | plane p =>
    rw [Node.M,vmin,hS]
    refine le_min h ?_
    have hp := planeBound_of hd.encloses p p.valid.good (vnonneg _) hx (δ:=0)
      (by rw [Node.val_X,Node.j,sub_self,abs_zero]; exact vnonneg _)
    apply hp.trans
    apply expUp_bound (Nat.zero_le _)
    rw [hd.M,val]
    push_cast
    exact le_of_eq (by ring)

theorem Node.bounds (hd : d.Fits r) {u : Node} (hx : u.X ≤ d.a) :
    val u.X ≤ r.a ∧ ‖endpointF9 r.a r.w (val u.X)‖ ≤ val (u.M d) ∧
    val (d.loNode u.j (u.M d))-1 ≤ d.proj r (val u.X) ∧
    d.proj r (val u.X) ≤ val (u.M d) := by
  have h : val u.X ≤ r.a := le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hx) (by norm_num)) hd.a
  have hn := node_norm hd u h
  refine ⟨h,hn,?_,?_⟩
  · rw [u.val_X] at hn ⊢
    exact Region.loNode_bound hd hn (u.M_le d)
  · apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hn

end
end Borcea.Seven
