import Borcea.FarFiniteBounds
import Borcea.FarFiniteTable

/-!
# Coverage of the finite separator scheme

After sorting, choose the largest prefix that lies below the threshold
for its own rank. Its length cannot be the final rank, by compression.
The actual separating value is the maximum of the next threshold and
the last distance in the chosen prefix.
-/
namespace Borcea.Far
noncomputable section
variable {m k : ℕ}

private def partition (hk : k ≤ m) : Fin k ⊕ Fin (m-k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private theorem left_val (hk : k ≤ m) (i : Fin k) :
    (partition hk (.inl i)).val = i.val := rfl

private theorem right_val (hk : k ≤ m) (i : Fin (m-k)) :
    (partition hk (.inr i)).val = k+i.val := rfl

private theorem prefix_bound {w : Fin m → ℂ} {a t : ℝ} (hk : k ≤ m)
    (ha : outerCut m ≤ a) (hp : 0 ≤ a) (hs : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hb : ∀ i : Fin m, i.val < k → ‖(a:ℂ)-w i‖ ≤ t) :
    (k:ℝ)*(outerCut m-t) ≤ m := by
  have hh := (Equiv.sum_comp (partition hk) (fun i => ‖w i‖)).trans_le hs
  rw [Fintype.sum_sum_type] at hh
  have h (i : Fin k) : outerCut m-t ≤ ‖w (partition hk (.inl i))‖ := by
    have hv := norm_sub_norm_le (a:ℂ) (w (partition hk (.inl i)))
    rw [Complex.norm_of_nonneg hp] at hv
    linarith only [ha,hv,hb (partition hk (.inl i)) (by rw [left_val]; exact i.isLt)]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact hu.trans (le_trans (le_add_of_nonneg_right (by positivity)) hh)

/-- The prefix inequalities are closed. A strict separation from the
next threshold forces contact with the final near point. -/
private theorem choose_rank (hm : 6 ≤ m) (hu : m ≤ 79)
    {w : Fin m → ℂ} {a : ℝ} (ha : outerCut m ≤ a) (hp : 0 ≤ a)
    (hs : (∑ i, ‖w i‖) ≤ (m:ℝ))
    (hd : Monotone (fun i => ‖(a:ℂ)-w i‖)) :
    ∃ k : ℕ, ∃ T : ℝ, k < lastRank m ∧ k+3 ≤ m ∧
      sep m (k+1) ≤ T ∧ T ≤ sep m k ∧
      (∀ i : Fin m, i.val < k → ‖(a:ℂ)-w i‖ ≤ T) ∧
      (∀ i : Fin m, k ≤ i.val → T ≤ ‖(a:ℂ)-w i‖) ∧
      (sep m (k+1) < T → ∃ i : Fin m, i.val < k ∧ ‖(a:ℂ)-w i‖ = T) := by
  classical
  obtain ⟨_,hL,hfinal,hrow⟩ := separator_table hm hu
  let P := fun j => ∀ i : Fin m, i.val < j → ‖(a:ℂ)-w i‖ ≤ sep m j
  let S := (Finset.range (lastRank m+1)).filter P
  have h₀ : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
    intro i hi; omega⟩
  let k := S.max' ⟨0,h₀⟩
  have hk : k ∈ S := S.max'_mem ⟨0,h₀⟩
  obtain ⟨hr,hkP⟩ := Finset.mem_filter.mp hk
  have hkL : k < lastRank m := by
    have hle := Finset.mem_range.mp hr
    by_contra! hn
    have he : k = lastRank m := by omega
    have hh := prefix_bound (k := k) (t := sep m k) (by omega) ha hp hs hkP
    rw [he] at hh
    exact (not_le.mpr hfinal) hh
  have hnext : ¬ P (k+1) := by
    intro h
    have hv : k+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
    exact (Nat.not_succ_le_self k) (Finset.le_max' S (k+1) hv)
  unfold P at hnext
  push Not at hnext
  obtain ⟨j,hj,hj'⟩ := hnext
  have hfar (i : Fin m) (hi : k ≤ i.val) : sep m (k+1) ≤ ‖(a:ℂ)-w i‖ :=
    hj'.le.trans (hd (show j ≤ i by omega))
  have ht := (hrow k hkL).2.1
  by_cases hk0 : k = 0
  · exact ⟨k,sep m (k+1),hkL,by omega,le_rfl,ht,fun _ h => by omega,
      hfar,fun h => (lt_irrefl _ h).elim⟩
  let u : Fin m := ⟨k-1,by omega⟩
  have hu' : u.val + 1 = k := by dsimp [u]; omega
  refine ⟨k,max (sep m (k+1)) ‖(a:ℂ)-w u‖,hkL,by omega,le_max_left _ _,
    max_le ht (hkP u (by omega)),?_,?_,?_⟩
  · intro i hi
    exact (hd (show i ≤ u by omega)).trans (le_max_right _ _)
  · intro i hi
    exact max_le (hfar i hi) (hd (show u ≤ i by omega))
  · intro h
    refine ⟨u,by omega,(max_eq_right ?_).symm⟩
    exact (lt_of_not_ge (fun h' => (not_le.mpr h) (max_le le_rfl h'))).le

/-- Every residual with a distant selection in degrees seven through
eighty belongs to an admissible rank and its closed separator interval. -/
theorem exists_finite_split (s : Residual m) (hm : 6 ≤ m) (hu : m ≤ 79)
    (ha : outerCut m ≤ s.a) :
    ∃ k h, ∃ d : FiniteSplit m k h, ∃ e : Fin k ⊕ Fin h ≃ Fin m,
      k < lastRank m ∧ d.lo = sep m (k+1) ∧ d.hi = sep m k ∧ d.a = s.a ∧
      (∀ i, d.b i = s.w (e (.inl i))) ∧ (∀ i, d.w i = s.w (e (.inr i))) := by
  classical
  let p := Tuple.sort (fun i => ‖(s.a:ℂ)-s.w i‖)
  let w := fun i => s.w (p i)
  have hd : Monotone (fun i => ‖(s.a:ℂ)-w i‖) :=
    Tuple.monotone_sort (fun i => ‖(s.a:ℂ)-s.w i‖)
  have hs : (∑ i, ‖w i‖) ≤ (m:ℝ) := (Equiv.sum_comp p (fun i => ‖s.w i‖)).trans_le s.sum_norm
  obtain ⟨k,T,hk,h₃,hlo,hhi,hnear,hfar,hhit⟩ := choose_rank hm hu ha s.pos.le hs hd
  have hkm : k ≤ m := by omega
  let e := (partition hkm).trans p
  have hb := (Equiv.sum_comp e (fun i => ‖s.w i‖)).trans_le s.sum_norm
  rw [Fintype.sum_sum_type] at hb
  obtain ⟨hl,_,hh⟩ := (separator_table hm hu).2.2.2 k hk
  refine ⟨k,m-k,⟨s.a,fun i => s.w (e (.inl i)),fun i => s.w (e (.inr i)),
    T,sep m (k+1),sep m k,by omega,hb,s.outer,ha,?_,?_,?_,?_,hlo,hhi,hl,hh,by omega⟩,
    e,hk,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · intro i
    exact ⟨s.closed _,hnear (partition hkm (.inl i)) i.isLt⟩
  · intro i
    exact hfar (partition hkm (.inr i)) (by rw [right_val]; omega)
  · intro i j hij
    exact hd (show partition hkm (.inl i) ≤ partition hkm (.inl j) from hij)
  · intro h
    obtain ⟨i,hi,hv⟩ := hhit h
    let j : Fin k := ⟨i.val,hi⟩
    refine ⟨j,?_⟩
    change ‖(s.a:ℂ)-w (partition hkm (.inl j))‖ = T
    rw [show partition hkm (.inl j) = i from Fin.ext rfl]
    exact hv

end
end Borcea.Far
