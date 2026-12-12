import Borcea.Coverage

/-!
# Exact separator list for degrees seven through eighty

The entries t_j are stored in hundredths. An integer check proves
the ordering, endpoints and strict rejection of the last rank. We
use the common denominator 600 to
represent the outer cutoff, which may be m/6.
-/
namespace Borcea.Far
noncomputable section

def separators : ℕ → List ℕ
  | 6  => [240,240,240,155,105]
  | 7  => [250,250,250,168,105]
  | 8  => [300,300,300,220,140]
  | 9  => [300,300,300,232,153]
  | 10 => [300,300,300,244,145]
  | 11 => [300,300,300,256,179,114]
  | 12 => [300,300,300,268,192,125]
  | 13 => [300,300,300,280,205,136]
  | 14 => [300,300,300,292,218,115]
  | 15 => [320,320,320,304,231,158,120]
  | 16 => [320,320,320,316,244,169,128]
  | 17 => [320,320,320,320,257,180,136]
  | 18 => [320,320,320,320,270,191,115]
  | 19 => [340,340,340,340,283,202,120]
  | 20 => [340,340,340,340,296,213,160,112]
  | 21 => [340,340,340,340,309,224,175,112]
  | 22 | 23 => [345,345,345,345,341,247,170,120,102]
  | 24 => [400,400,400,400,357,259,195,125,102]
  | m => if m ≤ 28 then
      let j := m-24
      [400,400,400,400,360,min 280 (259+12*j),195+9*j,125+5*j,102]
    else [375,375,375,375,355,320,260,189,119,102]

def lastRank (m : ℕ) := (separators m).length - 1
def sepEntry (m i : ℕ) := (separators m).getD i 0
def sep (m i : ℕ) : ℝ := (sepEntry m i:ℝ)/100

def cut600 (m : ℕ) : ℕ :=
  if m ≤ 6 then 2040 else if m ≤ 7 then 2100 else if m ≤ 14 then 2400
  else if m ≤ 18 then 2520 else if m ≤ 21 then 2640 else if m ≤ 23 then 2670
  else if m ≤ 28 then 3060 else 100*m

theorem cut_eq (m : ℕ) : (cut600 m:ℝ) = 600*outerCut m := by
  unfold cut600 outerCut
  split_ifs <;> push_cast <;> ring

private def verify (m : ℕ) : Bool :=
  decide (1 ≤ lastRank m ∧ lastRank m + 2 ≤ m ∧
    600*m + lastRank m * (6*sepEntry m (lastRank m)) < lastRank m * cut600 m ∧
    ∀ i : Fin (lastRank m),
      100 < sepEntry m (i.val+1) ∧ sepEntry m (i.val+1) ≤ sepEntry m i.val ∧
      6*sepEntry m i.val + 600 ≤ cut600 m)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem checked : ∀ i : Fin 74, verify (i.val+6) = true := by decide +kernel

theorem separator_table {m : ℕ} (hm : 6 ≤ m) (hu : m ≤ 79) :
    1 ≤ lastRank m ∧ lastRank m + 2 ≤ m ∧
    (m:ℝ) < (lastRank m:ℝ)*(outerCut m - sep m (lastRank m)) ∧
    ∀ i, i < lastRank m →
      1 < sep m (i+1) ∧ sep m (i+1) ≤ sep m i ∧ sep m i ≤ outerCut m - 1 := by
  have h := checked ⟨m-6,by omega⟩
  change verify (m-6+6) = true at h
  rw [Nat.sub_add_cancel hm,verify,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨h₁,h₂,?_,?_⟩
  · have hv : 600*(m:ℝ) + (lastRank m:ℝ)*(6*(sepEntry m (lastRank m):ℝ)) <
        (lastRank m:ℝ)*(cut600 m:ℝ) := by exact_mod_cast h₃
    rw [cut_eq] at hv
    unfold sep
    linarith only [hv]
  · intro i hi
    obtain ⟨hv,hw,hx⟩ := h₄ ⟨i,hi⟩
    have h₅ : 100 < (sepEntry m (i+1):ℝ) := by exact_mod_cast hv
    have h₆ : (sepEntry m (i+1):ℝ) ≤ sepEntry m i := by exact_mod_cast hw
    have h₇ : 6*(sepEntry m i:ℝ)+600 ≤ cut600 m := by exact_mod_cast hx
    rw [cut_eq] at h₇
    unfold sep
    exact ⟨by linarith,by linarith,by linarith⟩

end
end Borcea.Far
