import Borcea.Batch19I00
import Borcea.Batch19I01
import Borcea.Batch19I02
import Borcea.Batch19I03

namespace Borcea.Seven.Dense

theorem checked19 {i : Nat} (hl : 1 ≤ i) (hi : i < 22) :
    Solved (Weighted.highStart 19 i) ∨ Move.Solved (Weighted.highStart 19 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK19_1
  | 2 => exact Or.inl partOK19_2
  | 3 => exact Or.inl partOK19_3
  | 4 => exact Or.inl partOK19_4
  | 5 => exact Or.inl partOK19_5
  | 6 => exact Or.inl partOK19_6
  | 7 => exact Or.inr Move.partOK19_7
  | 8 => exact Or.inr Move.partOK19_8
  | 9 => exact Or.inr Move.partOK19_9
  | 10 => exact Or.inr Move.partOK19_10
  | 11 => exact Or.inr Move.partOK19_11
  | 12 => exact Or.inr Move.partOK19_12
  | 13 => exact Or.inr Move.partOK19_13
  | 14 => exact Or.inr Move.partOK19_14
  | 15 => exact Or.inr Move.partOK19_15
  | 16 => exact Or.inr Move.partOK19_16
  | 17 => exact Or.inr Move.partOK19_17
  | 18 => exact Or.inr Move.partOK19_18
  | 19 => exact Or.inr Move.partOK19_19
  | 20 => exact Or.inr Move.partOK19_20
  | 21 => exact Or.inr Move.partOK19_21
  | j+22 => omega

end Borcea.Seven.Dense
