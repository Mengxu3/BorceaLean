import Borcea.FastTurnCode

namespace Borcea.Seven
open Central
namespace Turn.Dir
variable {v : Dir} {d : Region} {e : Ep} {w : Nat}

private theorem larger_eq (x y : Nat) : larger x y = max x y := by
  rcases le_total x y with h|h
  · simp only [larger,Nat.ble_eq_true_of_le h,max_eq_right h,cond_true]
  · unfold larger
    cases h' : Nat.ble x y with
    | false => exact (max_eq_left h).symm
    | true => exact (max_eq_right (Nat.le_of_ble_eq_true h')).symm

private theorem quadratic_eq (v : Dir) (d : Region) (x : Nat) :
    quadratic (v.T*v.T) (2*(v.c*d.l+v.s*d.i)*v.N) x = v.q d x := by
  change v.T*v.T+x*x-2*(v.c*d.l+v.s*d.i)*v.N*x = _
  rw [q,Nat.pow_two,Nat.pow_two]
  congr 1
  ac_rfl

private theorem fastEdge_eq (v : Dir) (d : Region) (j : Nat) :
    v.fastEdge d j = v.edge d j := by
  unfold fastEdge segment edge
  rw [larger_eq]
  exact congrArg₂ max (quadratic_eq v d (d.a*v.c*j)) (quadratic_eq v d (d.b*v.c*j))

theorem ceil_le {p k x : Nat} (h : v.ceilOK p k x = true) :
    v.edgeBound p k ≤ x := by
  apply Nat.sqrt_lt'.mpr
  rw [Nat.pow_two v.T]
  exact Nat.blt_eq.mp h

theorem panels_le {j : Nat} (h : v.panelsOK d w j = true) :
    v.mesh d j ≤ panels w j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    change (v.panelsOK d w j && v.ceilOK (larger (v.fastEdge d j) (v.fastEdge d (j+1)))
      (d.M-1) (limb w (j+1))) = true at h
    rw [Bool.and_eq_true,larger_eq,fastEdge_eq,fastEdge_eq] at h
    rw [mesh]
    exact Nat.add_le_add (ih h.1) (Nat.mul_le_mul_left _ (ceil_le h.2))

theorem quick_sound (h : v.quick d e w = true) : v.check d e = true := by
  simp only [quick,fastEdge_eq,check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  exact ⟨h0,lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left _ (ceil_le h1)) (Nat.mul_le_mul_left _ (panels_le h2))) _) h3⟩
end Turn.Dir

namespace Dense
theorem solved_of_turn (d : Region) (β : Nat) (e : Ep) (w : Nat)
    (h : checkTurn d β e w = true) : Solved d := by
  rw [checkTurn,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨.leaf β e (.unit 0) [],?_⟩
  rw [runcheck,check,if_neg (not_le.mpr h.1)]
  exact Turn.Dir.quick_sound h.2

theorem fastLeaf_sound {d : Region} {β : Nat} {e : Ep} {u : Node} {ts : List Sample}
    (h : fastLeaf d β e u ts = true) : check d β e u ts = true := by
  unfold fastLeaf check at *
  split at h
  next hb => rwa [if_pos hb]
  next hb =>
    rw [if_neg hb]
    exact Turn.Dir.quick_sound (Bool.and_eq_true_iff.mp h).2

theorem fastRuncheck_sound {d : Region} {t : Run}
    (h : fastRuncheck d t = true) : runcheck d t = true := by
  induction t generalizing d with
  | «omit» => exact h
  | leaf b e u ts => exact fastLeaf_sound h
  | cutA u v ih jh | cutL u v ih jh | cutI u v ih jh =>
    simp only [fastRuncheck,runcheck,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,jh h.2⟩

theorem solved_of_fast (d : Region) (t : Run) (h : fastRuncheck d t = true) : Solved d :=
  ⟨t,fastRuncheck_sound h⟩

end Dense
end Borcea.Seven
