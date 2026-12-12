import Borcea.FarVerify
import Borcea.FarPolarRank
import Borcea.FarFiniteZero

/-! Connecting the integer polynomial calculation to the rational subdivision. -/
namespace Borcea.Far
open FiniteSplit

def units (x : ℚ) : ℕ := ⌊x*128⌋₊

def testDisk (d : ℕ) : DiskTest := fun h k R S L =>
  if k = 0 then decide (L ≤ 1) else
    let r := units R
    let s := units S
    let l := L.num.toNat
    decide (0 < r ∧ R = (r:ℚ)/128 ∧ S = (s:ℚ)/128 ∧ L = (l:ℚ)/L.den) &&
    Rank.verify d h k r s l L.den

theorem testDisk_sound (d : ℕ) : DiskSound (testDisk d) := by
  intro h k R S L he
  unfold testDisk at he
  split at he
  · rename_i hk
    simp only [DiskBound,hk,if_true]
    exact_mod_cast of_decide_eq_true he
  · rename_i hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hr,hR,hS,hL⟩,hc⟩ := he
    have ht := Rank.verify_sound (Nat.pos_of_ne_zero hk) hr L.den_pos hc
    have hu (t : ℚ) (n m : ℕ) (hh : t = (n:ℚ)/m) : (t:ℝ) = (n:ℝ)/m := by
      rw [hh]; push_cast; rfl
    have h₁ : (R:ℝ) = (units R:ℝ)/128 := by simpa only [Nat.cast_ofNat] using hu R _ 128 hR
    have h₂ : (S:ℝ) = (units S:ℝ)/128 := by simpa only [Nat.cast_ofNat] using hu S _ 128 hS
    rw [h₁,h₂,hu L _ _ hL]
    exact ht

/-- An arbitrary proposed table of lower bounds is safe. The units are
1/128 for the two radii and 1/(128·10^7) for the lower bound. -/
def propose (table : ℕ → ℕ → ℕ) : Candidate :=
  fun _ k R S => if k = 0 then 1 else (table (units R) (units S):ℚ)/1280000000

theorem finite_nonzero
    (ok : ∀ m k, (m,k) ∈ finiteRanks → 0 < k →
      ∃ (table : ℕ → ℕ → ℕ) (d depth : ℕ),
        Box.check_rank (testDisk d) (propose table) m k (m-k) depth = true) :
    FiniteCheck := by
  intro m k h hr d hlo hhi
  by_cases hk : k = 0
  · subst k
    have hm : 6 ≤ m := by
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
      simp only [Prod.mk.injEq] at hj
      omega
    exact d.zero_rank hm hlo
  obtain ⟨t,u,v,hv⟩ := ok m k hr (Nat.pos_of_ne_zero hk)
  have hh : m-k = h := by have := d.size; omega
  rw [hh] at hv
  exact (d.checked_rank hlo hhi (testDisk_sound _) hv).sound

end Borcea.Far
