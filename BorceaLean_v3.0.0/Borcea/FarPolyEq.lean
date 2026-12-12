import Borcea.FarPolyPack
import Borcea.FarPolySound

/-! An exact injectivity criterion for the nested evaluation. -/
namespace Borcea.Far.Check
variable {α : Type}
theorem mem_wt {i : α} {p : List α} (h : i ∈ p) (w : α → ℕ) :
    w i ≤ wt w 1 p := by
  induction p with
  | nil => simp at h
  | cons j p ih =>
    rw [wt,one_mul]
    rcases List.mem_cons.mp h with rfl|hi
    · exact Nat.le_add_right _ _
    · exact (ih hi).trans (Nat.le_add_left _ _)

theorem all_zero [Ops α] {f : α → ℤ} {w : α → ℕ} (hf : Law f w)
    {x : ℕ} {p : List α} (hh : readZ f x p = 0) (hw : wt w 1 p < x) :
    ∀ i ∈ p, f i = 0 := by
  induction p with
  | nil => simp
  | cons j p ih =>
    rw [readZ] at hh
    rw [wt, one_mul] at hw
    have h : (x:ℤ) ∣ f j := ⟨-readZ f x p,by linarith only [hh]⟩
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
      rw [Int.natAbs_natCast]
      exact (hf.ge j).trans_lt (by omega))
    rw [he,zero_add] at hh
    have hz := (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (by omega : x ≠ 0))
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h'
    · exact he
    · exact ih hz (by omega) i h'

theorem val_zero {g : α → ℝ} {p : List α} (x : ℝ)
    (hg : ∀ i ∈ p, g i = 0) : val g x p = 0 := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rw [val,hg j (by simp),ih (fun i hi => hg i (by simp [hi]))]
    ring

theorem decode (p : Poly) (hh : hash A Y B p = 0)
    (hw : cost 1 Y B p < A) (hv : cost 1 1 B p < Y) (hu : cost 1 1 1 p < B)
    (a y b : ℝ) : pe a y b p = 0 := by
  apply val_zero
  intro i hi
  have he := all_zero ((intLaw.lift B).lift Y) hh hw i hi
  have ht := (mem_wt hi (wt (wt Int.natAbs B) 1)).trans_lt hv
  apply val_zero
  intro j hj
  have hq := all_zero (intLaw.lift B) he ht j hj
  have hr := (mem_wt hj (wt Int.natAbs 1)).trans_lt
    ((mem_wt hi (wt (wt Int.natAbs 1) 1)).trans_lt hu)
  apply val_zero
  intro k hk
  have he' : k = 0 := all_zero intLaw hq hr k hk
  simp [he']

theorem recover {p q : Poly} (hh : hash A Y B p = hash A Y B q)
    (hw : cost 1 Y B p + cost 1 Y B q < A)
    (hv : cost 1 1 B p + cost 1 1 B q < Y)
    (hu : cost 1 1 1 p + cost 1 1 1 q < B)
    (a y b : ℝ) : pe a y b p = pe a y b q := by
  let d := add p (mul (lit (-1)) q)
  have hd : hash A Y B d = 0 := by
    have hl := polyLaw A Y B
    change hash A Y B (plus p (times (lit (-1)) q)) = 0
    rw [hl.add_read,hl.mul_read,hl.val_read,hh]
    ring
  have hc (a y t : ℕ) : cost a y t d ≤ cost a y t p + cost a y t q := by
    have hl := polyLaw a y t
    refine (hl.add_w p (times (lit (-1)) q)).trans (Nat.add_le_add_left ?_ _)
    simpa [hl.val_w] using hl.mul_w (lit (-1)) q
  have ht := decode d hd ((hc _ _ _).trans_lt hw) ((hc _ _ _).trans_lt hv)
      ((hc _ _ _).trans_lt hu) a y b
  rw [show d = add p (mul (lit (-1)) q) by rfl, pe_add,pe_mul,pe_lit] at ht
  norm_num at ht
  linarith

end Borcea.Far.Check
