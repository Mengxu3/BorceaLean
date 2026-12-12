import Borcea.ExteriorFast
import Borcea.ExteriorFirstCostSound
import Borcea.ExteriorFastArg
import Borcea.ExteriorFastRootSound

/-! Exact agreement of the two natural sums with the rational mesh,
including endpoint rounding and the clipped exponent. -/
namespace Borcea.Exterior.NatRange

private theorem Mfast_eq (h T B L : ℚ) : Mfast h T B L = Mbox h T B L := by
  simp only [Mfast,Mbox,roundSqrt,ceilSqrt,fastRoot_eq]

private theorem tally_eq {u : ℕ → ℚ} {f : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, ⌈u i * 1000000000⌉₊ = f i) : tally f n = meshTotal u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, meshTotal, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self _)]

private theorem E_eq (d : NatRange) (ht : d.t ≤ d.T) (ht' : 2*d.T ≤ 1000000000)
    (hb : d.b ≤ d.B) {n i : ℕ} (hn : 0 < n) (hi : i+1 ≤ 2*n) :
    d.r.E ((i:ℚ)/n) (((i+1:ℕ):ℚ)/n) = (d.Exp n i:ℚ)/1000000000 := by
  rw [Exp,arg_eq d ht ht' hb hn (Nat.le_succ i) hi]
  rfl

theorem scoreN_eq (d : NatRange) (g : NatGrid) (ht : d.t ≤ d.T)
    (ht' : 2*d.T ≤ 1000000000) (hb : d.b ≤ d.B) (hv : d.r.valid g.g = true) :
    d.scoreN g = d.r.score g.g := by
  have hu := hv
  simp only [Range.valid,decide_eq_true_eq] at hu
  obtain ⟨_,_,_,_,_,_,hn,hk,_⟩ := hu
  change 0 < g.n at hn
  change g.k ≤ 2*g.n at hk
  have h₁ : d.initial g = meshTotal (d.r.first g.g) g.k := by
    apply tally_eq
    intro i hi
    exact firstCost_eq d g hi hv (E_eq d ht ht' hb hn (hi.trans_le hk))
  have h₂ : d.terminal g = meshTotal (d.r.last g.g) (2*g.n-g.k) := by
    apply tally_eq
    intro i hi
    have h := E_eq d ht ht' hb (i:=g.k+i) hn (by omega)
    change ⌈d.r.E (((g.k+i:ℕ):ℚ)/g.n) (((g.k+(i+1):ℕ):ℚ)/g.n) * 1000000000⌉₊ =
      d.Exp g.n (g.k+i)
    rw [← Nat.add_assoc, h,div_mul_cancel₀ _ (by norm_num), Nat.ceil_natCast]
  unfold scoreN
  dsimp only
  rw [Mfast_eq,arg_eq d ht ht' hb hn le_rfl hk,h₁,h₂]
  rfl

theorem accept (d : NatRange) (g : NatGrid) (h : d.test g = true) :
    d.r.accept g.g = true := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,ht',hb⟩,hv⟩,hscore⟩ := h
  rw [Range.accept,Bool.and_eq_true,← scoreN_eq d g ht ht' hb hv]
  exact ⟨hv,hscore⟩
end Borcea.Exterior.NatRange
